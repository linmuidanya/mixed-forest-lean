import MixedForest.PairLater

/-! # Lossless normalization of the even components -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem singleBlocks (O : List Nat) :
    (O.map fun i => [i]).flatten=O ∧ (O.map fun i => [i]).map List.sum=O := by
  induction O with
  | nil => simp
  | cons i O ih => simp only [List.map_cons,List.flatten_cons,ih.1,ih.2];simp

/-- Preserve an actual edge if present. All remaining even components can be
taken consecutively on one path. The parity and the two-even flag are unchanged. -/
theorem reduceEvens (h : IsMixed F) (he : 2<evenCount F) :
    ∃ J, IsMixed J ∧ J.length<F.length ∧ evenCount J=2 ∧ J.sum=F.sum ∧
      oddCount J=oddCount F ∧ (2∈J ↔ 2∈F) ∧ contained F J := by
  obtain ⟨a,ha,hae,hr⟩ : ∃ a∈F, a%2=0 ∧ (2∈F → a=2) := by
    by_cases h₂ : 2∈F
    · exact ⟨2,h₂,rfl,fun _ => rfl⟩
    obtain ⟨a,ha,hae⟩ := h.2.2
    exact ⟨a,ha,hae,fun h' => (h₂ h').elim⟩
  have hfa := h.1 _ ha
  obtain ⟨E,O,hp,_,ho,hes,hol,_⟩ := splitParity (F.erase a)
  have hF := (List.perm_cons_erase ha).trans (hp.cons a)
  have hl := hF.length_eq
  rw [List.length_cons,List.length_append] at hl
  have hf := (perm_parameters (List.perm_cons_erase ha)).2.1
  rw [oddCount,hae] at hf
  have he' : 2≤E.length := by have := count_components F; omega
  have hE : ∀ i∈E, 2≤i := fun i hi => h.1 _ (hF.mem_iff.mpr (by simp [hi]))
  have hsum : 4≤E.sum := by
    have hn := (matchedOrders hE).1
    omega
  let J := a::E.sum::O
  have hJ : oddCount J=oddCount F := by
    have hx : ∀ K : List Nat, (∀ i∈K, i%2=1) → oddCount K=K.length := by
      intro K
      induction K with
      | nil => intro;rfl
      | cons i K ih =>
        intro hh
        rw [oddCount,hh i (by simp),ih (fun j hj => hh _ (by simp [hj])),List.length_cons]
        omega
    unfold J
    rw [oddCount,oddCount,hae,hx O ho];omega
  have hlen : J.length=O.length+2 := rfl
  have hem : evenCount J=2 := by have := count_components J;omega
  have hm : IsMixed J := by
    refine ⟨?_,count_odd_pos.mp (by rw [hJ];exact count_odd_pos.mpr h.2.1),
      count_even_pos.mp (by omega)⟩
    intro i hi
    simp only [J,List.mem_cons] at hi
    rcases hi with rfl|rfl|hi
    · exact hfa
    · omega
    · exact h.1 _ (hF.mem_iff.mpr (by simp [hi]))
  refine ⟨J,hm,by omega,hem,?_,hJ,?_,?_⟩
  · rw [perm_total hF]
    simp [J]
  · constructor
    · intro hi
      simp only [J,List.mem_cons] at hi
      rcases hi with ha'|hh|hi
      · exact ha' ▸ ha
      · omega
      · exact hF.mem_iff.mpr (by simp [hi])
    · intro hi
      simp [J,hr hi]
  · let blocks := [a]::E::(O.map fun i => [i])
    have hh : blocks.flatten=a::(E++O) := by
      simp only [blocks,List.flatten_cons,(singleBlocks O).1];rfl
    have hk : blocks.map List.sum=J := by
      simp only [blocks,List.map_cons,(singleBlocks O).2];simp [J]
    rw [←hk]
    apply cutGroups
    rwa [hh]

theorem regroupValue (he : 2<evenCount F) (hj : evenCount J=2) (hs : J.sum=F.sum)
    (ho : oddCount J=oddCount F) (h₂ : 2∈J ↔ 2∈F) (hn : F.sum<n) :
    mixedValue n J=mixedValue n F := by
  have hb : matchingBudget J=matchingBudget F := by
    have := sum_eq_twice_budget_add_oddCount F
    have := sum_eq_twice_budget_add_oddCount J
    omega
  have hc : J.contains 2=F.contains 2 := by
    apply Bool.eq_iff_iff.mpr
    simpa using h₂
  rw [mixedValue_general (.inr (by omega)),mixedValue_general (.inr hn),hs,hb,hc,hj,
    ite_eq_right (show (2:Nat)≠1 by omega),ite_eq_right (show evenCount F≠1 by omega)]


end
end MixedForest
