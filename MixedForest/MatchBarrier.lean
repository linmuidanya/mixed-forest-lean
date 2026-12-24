import MixedForest.MatchClosure

/-! # A component-count consequence of Tutte's matching theorem -/

namespace MixedForest
open EvenForest Classical
noncomputable section
variable {α : Type} {E H : α → α → Prop} {V U W D A B : List α} {a b c x y z : α}


/- We prove the implication by Tutte's edge-maximal obstruction argument.
Counting all remaining cliques, instead of just odd cliques, suffices here. -/
theorem matchPartition (E : α → α → Prop) (V : List α) :
    ∃ A B, V.Perm (A++B) ∧ Matched E A ∧
      (∀ i∈B, ∀ j∈B,i≠j → ¬E i j) := by
  by_cases h : ∃ i∈V, ∃ j∈V,i≠j ∧ E i j
  · obtain ⟨i,hi,j,hj,hn,he⟩ := h
    have hi' := List.perm_cons_erase hi
    have hj' := List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hn)).mpr hj)
    obtain ⟨A,B,ha,hb,hc⟩ := matchPartition E ((V.erase i).erase j)
    exact ⟨i::j::A,B,hi'.trans ((hj'.trans (ha.cons j)).cons i),hb.push he,hc⟩
  exact ⟨[],V,.refl _,matchNil E,fun i hi j hj hij he => h ⟨i,hi,j,hj,hij,he⟩⟩
termination_by V.length
decreasing_by
  have := hi'.length_eq
  have := hj'.length_eq
  simp only [List.length_cons] at *;omega

theorem universalMatch (E : α → α → Prop) (D B : List α)
    (h : ∀ i∈D,∀ j∈D++B,E i j) (hl : B.length≤D.length)
    (he : (B.length+D.length)%2=0) : Matched E (D++B) := by
  cases B with
  | nil =>
    cases D with
    | nil => exact matchNil E
    | cons i D =>
      cases D with
      | nil => contradiction
      | cons j D =>
        have ha := universalMatch E D [] (by simp at *;grind) (by simp) (by simp at *;omega)
        exact ha.push (h i (by simp) j (by simp))
  | cons j B =>
    cases D with
    | nil => simp at hl
    | cons i D =>
      have ha := universalMatch E D B (by simp at *;grind) (by simp at *;omega) (by simp at *;omega)
      have hp : (D++j::B).Perm (j::(D++B)) := by
        exact List.perm_append_comm.trans (List.perm_append_comm.cons j)
      exact (ha.push (h i (by simp) j (by simp))).perm (hp.cons i).symm
termination_by D.length

/-- Saturating the obstruction and deleting universal vertices leaves cliques.
Retain the relation in order to count separated classes after pre-matching
arbitrary unused pairs of row vertices. -/
structure MatchBarrier (E : α → α → Prop) (V D : List α) (H : α → α → Prop) : Prop where
  distinct : V.Nodup
  even : V.length%2=0
  removed : D.Nodup
  removeIn : ∀ i∈D,i∈V
  coversAll : ∀ i∈D,∀ j∈V,H i j
  miss : ¬Matched H V
  extendsRel : ∀ i j,E i j → H i j
  sym : ∀ i j,H i j → H j i
  refl : ∀ i∈V,H i i
  step : ∀ {i j k},i∈V → j∈V → k∈V → j∉D → H i j → H j k → H i k

theorem matchBarrier (hd : V.Nodup) (he : V.length%2=0) (hs : ∀ i j,E i j → E j i)
    (hn : ¬Matched E V) : ∃ (D : List α) (H : α → α → Prop), MatchBarrier E V D H := by
  obtain ⟨H,hh,hr,hf,hp⟩ := matchSaturate hd hn hs
  let D := V.filter (fun x => decide (covers H V x))
  have hdv : ∀ i, i∈D ↔ i∈V ∧ covers H V i := by simp [D]
  refine ⟨D,H,hd,he,hd.filter _,fun i hi => ((hdv i).mp hi).1,fun i hi => ((hdv i).mp hi).2,
    hf,hh,hr,?_,?_⟩
  · intro i hi
    apply Classical.byContradiction; intro hn
    obtain ⟨L,hL,_⟩ := hp i hi i hi hn
    have := hL.nodup_iff.mp hd
    simp at this
  intro i j k hi hj hk hn he he'
  exact Classical.byContradiction fun h =>
    hn ((hdv j).mpr ⟨hj,saturatedMiddle hd hf hr hp hi hj hk he he' h⟩)

theorem MatchBarrier.crowd (h : MatchBarrier E V D H) (P L : List α)
    (hp : P.Nodup) (hv : ∀ i∈P, i∈V ∧ i∉D) (hm : Matched E P)
    (hc : ∀ i∈V, i∉D → i∉P → ∃ a∈L, a∈V ∧ a∉D ∧ H i a) :
    D.length+2≤L.length := by
  let Q := V.filter fun x => decide (x∉D ∧ x∉P)
  have hQ : ∀ i, i∈Q ↔ i∈V ∧ i∉D ∧ i∉P := by simp [Q]
  have hn : (P++D++Q).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨List.nodup_append.mpr ⟨hp,h.removed,fun i hi j hj he => (hv i hi).2 (he.symm ▸ hj)⟩,
      h.distinct.filter _,by simp only [List.mem_append,hQ];grind⟩
  have h₀ := h.removeIn
  have h₁ := (List.perm_ext_iff_of_nodup hn h.distinct).mpr (by
    simp only [List.mem_append,hQ];grind)
  obtain ⟨A,Z,hw,ha,hz⟩ := matchPartition H Q
  have hsub : ∀ i∈Z,i∈V ∧ i∉D ∧ i∉P :=
    fun i hi => (hQ i).mp (hw.mem_iff.mpr (List.mem_append_right _ hi))
  have hz' := (List.nodup_append.mp (hw.nodup_iff.mp (show Q.Nodup from h.distinct.filter _))).2.1
  have hl : D.length+2≤Z.length := by
    have h₂ := h₁.length_eq
    have h₃ := hw.length_eq
    have h₄ := ha.even
    have h₅ := hm.even
    have h₆ := h.even
    simp only [List.length_append] at h₂ h₃
    apply Classical.byContradiction;intro hj
    have hj' := universalMatch H D Z (by
      intro i hi j hj'
      exact h.coversAll i hi j ((List.mem_append.mp hj').elim
        (h.removeIn j) (fun h => (hsub j h).1))) (by omega) (by omega)
    apply h.miss
    have hg : ((D++Z)++A).Perm (D++Q) := by
      rw [List.append_assoc]
      exact (List.perm_append_comm.trans hw.symm).append_left _
    have hg' := ((hm.up h.extendsRel).plus ((hj'.plus ha).perm hg))
    rw [List.append_assoc] at h₁
    exact hg'.perm h₁
  have hx : ∀ i,∃ a,i∈Z → a∈L ∧ a∈V ∧ a∉D ∧ H i a := by
    intro i
    by_cases hi : i∈Z
    · obtain ⟨h₁,h₂,h₃⟩ := hsub i hi
      obtain ⟨j,hj⟩ := hc i h₁ h₂ h₃
      exact ⟨j,fun _ => hj⟩
    exact ⟨i,fun h => False.elim (hi h)⟩
  let f i := (hx i).choose
  have hf : ∀ i∈Z, f i∈L ∧ f i∈V ∧ f i∉D ∧ H i (f i) := fun i => (hx i).choose_spec
  have hu := mappedDistinct (f:=f) hz' (by
    intro i hi j hj he
    apply Classical.byContradiction;intro hne
    have ha := hf i hi
    have hb := hf j hj
    rw [←he] at hb
    exact hz i hi j hj hne (h.step (hsub i hi).1 ha.2.1 (hsub j hj).1 ha.2.2.1 ha.2.2.2
      (h.sym _ _ hb.2.2.2)))
  have hlen := lenSubset hu (r:=L) (by
    intro i hi;obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi;exact (hf _ hj).1)
  rw [List.length_map] at hlen
  omega

end
end MixedForest
