import MixedForest.DeletionFamily

/-!
# The first two orders of a host when a component is an edge

We add an isolated vertex to a graph avoiding the deletion family. Any pattern
vertex that uses it can be moved to an unused old vertex. This proves the
additional spanning assertion following the corollary in Wang's manuscript.
-/

namespace MixedForest
open EvenForest Classical
noncomputable section
variable {m n : Nat} {F : List Nat} {G : Graph n}

private theorem mappedPairSource (φ : Fin m → Fin n) (x y : Fin m) {g : Edge n}
    (h : g ∈ edgeBetween (φ x) (φ y)) :
    ∃ f ∈ edgeBetween x y, g ∈ edgeBetween (φ f.val.1) (φ f.val.2) := by
  by_cases he : x = y
  · subst y; simp [edgeBetween] at h
  obtain ⟨f,hf⟩ := pairExists he
  have hmem : f ∈ edgeBetween x y := by simp [hf]
  refine ⟨f,hmem,?_⟩
  rcases pairVertices hmem with hxy|hyx
  · rwa [hxy.1,hxy.2]
  rw [hyx.1, hyx.2]
  simp only [edgeBetween] at h ⊢
  split at h <;> split <;> grind

private theorem mappedPathSource (φ : Fin m → Fin n) (p : WalkList m) {g : Edge n}
    (h : g ∈ pathEdges (p.map φ)) :
    ∃ f ∈ pathEdges p, g ∈ edgeBetween (φ f.val.1) (φ f.val.2) := by
  induction p with
  | nil => simp [pathEdges] at h
  | cons x xs ih =>
    cases xs with
    | nil => simp [pathEdges] at h
    | cons y ys =>
      rw [List.map_cons,List.map_cons,pathEdges] at h
      rw [pathEdges]
      rcases List.mem_append.mp h with h|h
      · obtain ⟨f,hf,hg⟩ := mappedPairSource φ x y h
        exact ⟨_,List.mem_append_left _ hf,hg⟩
      obtain ⟨f,hf,hg⟩ := ih h
      exact ⟨_,List.mem_append_right _ hf,hg⟩

/-- Identify the new vertex with a vertex unused by the chosen copy. -/
private theorem foldIsolate {p : WalkList (n+1)} (hl : p.length ≤ n)
    (hn : 0 < n) :
    ∃ φ : Fin (n+1) → Fin n, (∀ x, φ x.castSucc = x) ∧
      ∀ x ∈ p, ∀ y ∈ p, φ x = φ y → x = y := by
  have hr : ∃ z : Fin (n+1), z ∉ p := by
    apply Classical.byContradiction
    intro hu
    have := lenSubset (List.nodup_finRange (n+1)) (r := p)
      (fun v _ => Classical.byContradiction fun hv => hu ⟨v,hv⟩)
    rw [List.length_finRange] at this
    omega
  obtain ⟨z,hz⟩ := hr
  let r : Fin n := if h : z.val < n then ⟨z.val,h⟩ else ⟨0,hn⟩
  let φ : Fin (n+1) → Fin n := fun x => if h : x.val < n then ⟨x.val,h⟩ else r
  refine ⟨φ,fun x => by simp [φ],?_⟩
  intro x hx y hy he
  have hx' : x ≠ z := fun eq => hz (eq ▸ hx)
  have hy' : y ≠ z := fun eq => hz (eq ▸ hy)
  replace he := congrArg Fin.val he
  by_cases hxv : x.val < n <;> by_cases hyv : y.val < n <;> by_cases hzv : z.val < n <;>
    simp [φ,r,hxv,hyv,hzv] at he <;> omega

/-- Extend G by an isolated vertex, with all old edges on the first n vertices. -/
def withIsolate (G : Graph n) : Graph (n+1) := fun g => ∃ e, G e ∧ coneEdge e = g

theorem withIsolate_size (G : Graph n) : size (withIsolate G) = size G := by
  have hd : ((edges G).map coneEdge).Nodup := by
    refine mappedDistinct (edgeListNodup _) ?_
    intro e _ f _ h
    have h₁ := congrArg (fun g : Edge (n+1) => g.val.1) h
    have h₂ := congrArg (fun g : Edge (n+1) => g.val.2) h
    exact Subtype.ext (Prod.ext (Fin.castSucc_inj.mp h₁) (Fin.castSucc_inj.mp h₂))
  have h := lenAgree (edgeListNodup (withIsolate G)) hd (by intro g;simp [withIsolate,memEdges])
  rw [List.length_map] at h
  exact h

theorem deletionPullIsolate (h : IsMixed F) (hn : F.sum ≤ n)
    (hd : HasEdgeDeletion (withIsolate G) F) : HasEdgeDeletion G F := by
  obtain ⟨ps,hp,a,_,ha⟩ := hd
  have hl : ps.flatten.length ≤ n := by rw [List.length_flatten,hp.1];exact hn
  obtain ⟨φ,hφ,hi⟩ := foldIsolate hl (by have := h.sizes;omega)
  let qs := ps.map (List.map φ)
  have hq : IsCopy F qs := by
    refine ⟨?_,?_⟩
    · simpa [qs,List.map_map,Function.comp_def] using hp.1
    · unfold qs
      rw [←List.map_flatten]
      exact mappedDistinct hp.2 hi
  have hu (e) (he : e ∈ qs.flatMap pathEdges) (hg : ¬ G e) :
      e ∈ edgeBetween (φ a.val.1) (φ a.val.2) := by
    obtain ⟨q,hq,he⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨f,hf,he'⟩ := mappedPathSource φ p he
    by_cases heq : f = a
    · exact heq ▸ he'
    obtain ⟨g,hg',rfl⟩ := ha f (List.mem_flatMap.mpr ⟨_,hp,hf⟩) heq
    have heq : e = g := by
      simpa [coneEdge,hφ,edgeBetween,g.property] using he'
    exact False.elim (hg (heq.symm ▸ hg'))
  refine ⟨qs,hq,?_⟩
  by_cases hbad : ∃ e ∈ qs.flatMap pathEdges, ¬ G e
  · obtain ⟨e,he,hg⟩ := hbad
    refine ⟨_,he,fun f hf hne => ?_⟩
    apply Classical.byContradiction
    intro hgf
    have h₁ := hu e he hg
    have h₂ := hu f hf hgf
    obtain ⟨z,hz⟩ := pairExists (show φ a.val.1 ≠ φ a.val.2 by
      intro heq; simp [heq,edgeBetween] at h₁)
    rw [hz,List.mem_singleton] at h₁ h₂
    exact hne (h₂.trans h₁.symm)
  obtain ⟨e,he⟩ := mixedCopyEdge h hq
  exact ⟨_,he,fun f hf _ => Classical.byContradiction fun hf' => hbad ⟨_,hf,hf'⟩⟩

theorem deletionTuran_mono_step (h : IsMixed F) (hn : F.sum ≤ n) :
    deletionTuran n F ≤ deletionTuran (n+1) F := by
  apply deletionTuran_le_iff.mpr
  intro G hg
  rw [←withIsolate_size G]
  exact deletionWitness (fun h' => hg (deletionPullIsolate h hn h'))

private theorem firstSplitPrice (b q : Nat) (hb : 1 ≤ b) (hq : 2 ≤ q) :
    splitValue (2*b+q+5) b + 2 ≤ chooseTwo (2*b+q+1) := by
  have h₁ := twiceChoose (2*b+q+1)
  have h₂ := twiceChoose (b+1)
  have h₃ : 3*b ≤ b*b + 2 := by
    obtain rfl|hb' : b = 1 ∨ 2 ≤ b := by omega
    · decide
    have := Nat.mul_le_mul_left (b-1) hb'
    have hh : b*(b-1)+b=b*b := by
      rw [←Nat.mul_succ,show (b-1).succ=b by omega]
    rw [Nat.mul_comm (b-1) b] at this
    omega
  have h₄ := Nat.mul_le_mul_left (2*b+q+3) hq
  have h₅ := Nat.mul_le_mul_left (2*b+q+1) (show 2 ≤ 2*b+q by omega)
  unfold splitValue
  grind

/-- At least two odd components make the clique term decisive one vertex
above the spanning host, for either number of even components. -/
theorem firstNonspanning (h : IsMixed F) (he : 2 ∈ F) (hq : 2 ≤ oddCount F) :
    antiRamsey (F.sum+1) F = chooseTwo (F.sum-3)+1 := by
  have hh := budget_length h.1
  have ht := count_components F
  have hp := count_even_pos.mpr h.2.2
  have hb : 1 ≤ matchingBudget F - 2 := by omega
  have hs := sum_eq_twice_budget_add_oddCount F
  have h₁ : F.sum + 1 = 2*(matchingBudget F-2)+oddCount F+5 := by omega
  have h₂ : F.sum - 3 = 2*(matchingBudget F-2)+oddCount F+1 := by omega
  have h₃ := firstSplitPrice _ _ hb hq
  rw [←h₁,←h₂] at h₃
  rw [antiRamsey_mixed_edge _ _ h (by omega) he]
  split <;> omega

theorem deletionTuran_spanning (h : IsMixed F) (he : 2 ∈ F) (hq : 2 ≤ oddCount F) :
    deletionTuran F.sum F = chooseTwo (F.sum-3) := by
  have hl := deletionClique h (Nat.le_refl _)
  simp only [List.contains_iff_mem, he, ite_true,Nat.sub_sub] at hl
  change chooseTwo (F.sum-3) ≤ deletionTuran F.sum F at hl
  have hu := deletionTuran_mono_step h (Nat.le_refl _)
  rw [deletionTuran_mixed (F.sum+1) F h (by simp [he]),firstNonspanning h he hq] at hu
  omega

theorem spanningDifference (h : IsMixed F) (he : 2 ∈ F) (hq : 2 ≤ oddCount F) :
    antiRamsey F.sum F =
      deletionTuran F.sum F + 1 + (if 3 ∈ F then 0 else 1) := by
  rw [antiRamsey_mixed_edge_spanning _ h he, deletionTuran_spanning h he hq]

end
end MixedForest
