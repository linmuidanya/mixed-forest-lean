import MixedForest.Twelve

/-! # The two-odd case of the nonspanning transition -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem pairSideOrders (hf : IsMixed F) (h2 : 2∈F) (hq : oddCount F=2)
    (hd : d+1=matchingBudget F) (h₀ : 4≤d) :
    ∃ I J, F.Perm (I++J) ∧ 5≤I.sum ∧ I.sum≤d+1 ∧ d+3≤J.sum ∧ J.sum≤2*d-1 := by
  have := sum_eq_twice_budget_add_oddCount F
  by_cases h3 : 3∈F
  · have hp := List.perm_cons_erase h3
    have ht : 2∈F.erase 3 := by
      exact (List.mem_cons.mp (hp.mem_iff.mp h2)).resolve_left (by decide)
    have hperm := hp.trans ((List.perm_cons_erase ht).cons 3)
    have := perm_total hperm;rw [List.sum_cons,List.sum_cons] at this
    exact ⟨[3,2],_,hperm,by decide,by simp;omega,by omega,by omega⟩
  obtain ⟨E,O,hp,he,ho,-,hl,-⟩ := splitParity F
  have hE : 2≤E.sum := by
    have hi := (List.mem_append.mp (hp.mem_iff.mp h2)).resolve_right
      (fun hi => by have := ho _ hi;omega)
    have h := perm_total (List.perm_cons_erase hi);rw [List.sum_cons] at h;omega
  have hO (i) (hi : i∈O) : 5≤i := by
    have hI := hp.mem_iff.mpr (List.mem_append_right _ hi)
    have := hf.1 _ hI;have := ho _ hi
    have : i≠3 := fun hh => h3 (hh ▸ hI);omega
  have := perm_total hp;rw [List.sum_append] at this
  have h₁ : ∃ u, u∈O ∧ u≤d+1 := by
    apply Classical.byContradiction;intro hu
    have := sumAtLeast (F:=O) (d:=d+2) (by intro u hx;exact Nat.lt_of_not_ge fun h => hu ⟨_,hx,h⟩)
    rw [show O.length=2 by omega,Nat.mul_two] at this;omega
  obtain ⟨u,hu,hU⟩ := h₁
  have hh := hO _ hu
  have hm := List.perm_cons_erase (hp.mem_iff.mpr (List.mem_append_right _ hu))
  have := perm_total hm;rw [List.sum_cons] at this
  exact ⟨[u],_,hm,by simp;omega,by simp;omega,by omega,by omega⟩

theorem laterTwoOdd (hr : rep c G) (hf : IsMixed F) (h2 : 2∈F)
    (hq : oddCount F=2) (hd : d+1=matchingBudget F) (h₀ : 4≤d)
    (hk : antiRamsey (n-1) F+d≤UsesColors c) (hhost : 2*d+7≤n) :
    HasRainbowCopy c F := by
  have := sum_eq_twice_budget_add_oddCount F
  obtain ⟨I,J,hp,h₁,h₂,h₃,h₄⟩ := pairSideOrders hf h2 hq hd h₀
  apply Classical.byContradiction;intro ho
  have hm := soleMinimum hr ho hk
  apply ho
  by_cases hg : connected G (allV n)
  · by_cases hg' : twoConnected G (allV n)
    · have hy : ¬hasPath G (allV n) F.sum := fun hh =>
        ho ((Packs.fromLong hh (by omega) (Nat.le_refl _)).rainbowCopy hr)
      obtain ⟨C,hC,hL⟩ := circumferenceMin hg' (by omega : 1≤d)
        (by rw [cardAll];omega) (fun x _ => by rw [ambientDegree];exact hm x)
      obtain ⟨f,h⟩ := oriented hC
      have hu := connectedCycleRoom hg hC.1 (by omega) (by omega) hy
      by_cases hC₀ : C.length=F.sum-2
      · exact cycleAndEdge hr hf h2 (by omega) hC.1 hC₀
      by_cases hi : noCross G (outside (verts C)) (outside (verts C))
      · obtain ⟨A,hA,he⟩ := h.largeIndependent hi hm (by omega) (by omega) (by omega)
        exact exclusiveRows hr hf (by omega) hA (by omega)
      by_cases hb : 5≤d
      · exact (hi (h.outsideIndependent hg hm hL (by omega : F.sum=2*d+2+2)
          (by omega) (by omega) hy)).elim
      have hs := perm_total hp;rw [List.sum_append] at hs
      have h₅ := cutGroups [I,J] (F:=F) (by simpa using hp)
      simp only [List.map_cons,List.map_nil,show I.sum=5 by omega,show J.sum=7 by omega] at h₅
      exact twelveTails hr hf h2 h₅ (by omega) (by omega) hg
        (by intro v;have := hm v;omega) h (by omega) hi
    obtain ⟨v,hv⟩ : ∃ v, ¬connected G (without (allV n) v) := by
      apply Classical.byContradiction;intro he
      exact hg' ⟨by rw [cardAll];omega,hg,fun x _ => Classical.byContradiction (fun h => he ⟨x,h⟩)⟩
    exact cutTwoGroups hr hp (by omega) h₂ (by omega) h₄ (by omega) (by omega) hm hg hv
  exact apartTwoGroups hr hp (by omega) h₂ (by omega) h₄ (by omega) (by omega) hm hg


theorem noTripleBudget (h : IsMixed F) (h₃ : 3∉F) : 2*oddCount F+1≤matchingBudget F := by
  obtain ⟨E,O,hp,he,ho,-,hl,-⟩ := splitParity F
  have hE : 2≤E.sum := by
    obtain ⟨i,hi,hi'⟩ := h.2.2
    have := h.1 _ hi
    have hm := (List.mem_append.mp (hp.mem_iff.mp hi)).resolve_right
      (fun hi => by have := ho _ hi;omega)
    have h := perm_total (List.perm_cons_erase hm);rw [List.sum_cons] at h;omega
  have hh := sumAtLeast (F:=O) (d:=5) (by
    intro i hi
    have hI := hp.mem_iff.mpr (List.mem_append_right _ hi)
    have := h.1 _ hI;have := ho _ hi
    have : i≠3 := fun hh => h₃ (hh ▸ hI);omega)
  have := perm_total hp;rw [List.sum_append] at this
  have := sum_eq_twice_budget_add_oddCount F
  omega

/-- All later hosts for a genuine edge. No folded forest is assumed here.
The degree increment on the linear part is enough once its previous
order has been proved, including the integral tie. -/
theorem pairPropagation {n : Nat} (h : IsMixed F) (h2 : 2∈F)
    (ht : 3∉F ∨ oddCount F=2 ∧ 5≤matchingBudget F) (hq : 2≤oddCount F)
    (core : ∀ u, F.sum<u → edgeBand F u → antiRamsey u F=mixedValue u F)
    (hn : F.sum<n) : antiRamsey n F=mixedValue n F := by
  by_cases hv : edgeBand F n
  · exact core n hn hv
  let d := matchingBudget F-1
  have := h.sizes.1
  have he : d+1=matchingBudget F := by unfold d;omega
  have hb : 2*oddCount F≤d := by
    rcases ht with hh|hh
    · have := noTripleBudget h hh;omega
    omega
  have hN := sum_eq_twice_budget_add_oddCount F
  have hl : chooseTwo (F.sum-3)≤splitValue (n-1) (matchingBudget F-2)+soleExtra F :=
    Nat.le_of_not_gt hv
  have hz : 2*d+3*oddCount F+1≤n := by
    apply roomWithEdge hq (by omega) (by omega)
    rw [show 2*d+oddCount F-1=F.sum-3 by omega,show d-1=matchingBudget F-2 by omega]
    unfold soleExtra at hl;split at hl <;> omega
  have hp := pairPropagation h h2 ht hq core (n:=n-1) (by omega)
  have hu := splitStep (show matchingBudget F-2<n by omega)
  refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower _ _ h (by omega))
  intro c ha
  apply Nat.le_of_not_gt;intro ha'
  obtain ⟨G,hG⟩ := getRep c
  have hk : antiRamsey (n-1) F+d≤UsesColors c := by
    rw [hp,mixedValue_general (.inr (by omega))]
    rw [mixedValue_general (.inr hn)] at ha'
    simp only [show F.contains 2=true by simp [h2],↓reduceIte,Nat.sub_sub,show (2:Nat)+1=3 from rfl] at ha' ⊢
    unfold soleExtra at hl;omega
  apply ha
  by_cases hq' : oddCount F=2
  · exact laterTwoOdd hG h h2 hq' he (by omega) hk (by omega)
  exact laterWithEdgeGraph hG h h2 (ht.resolve_right (by omega)) (by omega) hk he hz
termination_by n
decreasing_by omega

end
end MixedForest
