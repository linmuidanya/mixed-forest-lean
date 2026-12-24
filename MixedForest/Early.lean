import MixedForest.Lower
import EvenForest.Main

/-! Exact graph-theoretic upper bounds for the clique interval with even
total order. We use the proved Yuan even-path and reserve-edge theorems
in EvenForest. A literal edge is kept separate. -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}

theorem heldEdge (h2 : 2 ∈ F) (ht : F.sum = 2*m) :
    contained F (D m) := by
  have hp := List.perm_cons_erase h2
  have hs := perm_total hp
  rw [List.sum_cons] at hs
  have hd : D m = [(F.erase 2).sum, [2].sum] := by
    unfold D
    rw [show 2*m-2 = (F.erase 2).sum by omega]; rfl
  rw [hd]
  exact cutPair (hp.trans (List.perm_append_comm (l₁ := [2]) (l₂ := F.erase 2)))

theorem mixedValue_general (h : 2 ∉ F ∨ F.sum < n) :
    mixedValue n F =
      max (chooseTwo (F.sum - 2 - (if F.contains 2 then 1 else 0)) + 1)
        (splitValue n (matchingBudget F - 2) + 1 + (if evenCount F = 1 then 1 else 0)) := by
  have : ¬(2 ∈ F ∧ n = F.sum) := by rcases h with h|h <;> grind
  simp only [mixedValue,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,this,ite_false]

theorem mixedValue_spanning (h : 2 ∈ F) :
    mixedValue F.sum F =
      chooseTwo (F.sum-3) + 1 + (if 3 ∈ F then 0 else 1) := by
  simp [mixedValue,h]

theorem cliqueInterval_noEdge (h : IsMixed F) (hn : F.sum ≤ n)
    (hs : F.sum = 2*m) (h2 : 2 ∉ F) (hi : 4*n+6 ≤ 5*F.sum) :
    antiRamsey n F = mixedValue n F := by
  have := h.sizes
  have hm : 3 ≤ m := by omega
  have hm' : 2*m ≤ n := by omega
  apply Nat.le_antisymm _ (classification_lower n F h hn)
  have hc := monotoneAR (cut_one F) (n := n) (by simpa)
  rw [hs,yuanEvenPath hm hm'] at hc
  have := differenceC (by omega : 2 ≤ m) hm'
  have := Nat.mul_le_mul_left (m-2) (show 2*n ≤ 5*m-3 by omega)
  rw [mixedValue_general (.inl h2)]
  apply Nat.le_trans _ (Nat.le_max_left _ _)
  rw [hs,show (if F.contains 2 then 1 else 0) = 0 by simp [h2], Nat.sub_zero]
  change antiRamsey n F ≤ C m
  omega

theorem cliqueInterval_edge (h : IsMixed F) (hn : F.sum < n)
    (hs : F.sum = 2*m) (h2 : 2 ∈ F) (hi : 4*n+14 ≤ 5*F.sum) :
    antiRamsey n F = mixedValue n F := by
  have := h.sizes
  have hm : 3 ≤ m := by omega
  have hm' : 2*m < n := by omega
  apply Nat.le_antisymm _ (classification_lower n F h (by omega))
  have hc := Nat.le_trans (monotoneAR (heldEdge h2 hs) (n := n) (by simp [D]; omega))
    (nonspanningD hm hm')
  have := (matchComparison hm (Nat.le_of_lt hm')).1.mpr (by unfold twiceT; omega)
  rw [mixedValue_general (.inr hn)]
  apply Nat.le_trans _ (Nat.le_max_left _ _)
  rw [hs,show (if F.contains 2 then 1 else 0) = 1 by simp [h2],Nat.sub_sub]
  change antiRamsey n F ≤ K m
  omega

theorem earlyClassification (h : IsMixed F) (hn : F.sum ≤ n)
    (hp : F.sum % 2 = 0) (hg : 2 ∉ F ∨ F.sum < n)
    (hi : 4*n + (if 2 ∈ F then 14 else 6) ≤ 5*F.sum) :
    antiRamsey n F = mixedValue n F := by
  have ht : F.sum = 2*(F.sum/2) := by omega
  by_cases h2 : 2 ∈ F
  · exact cliqueInterval_edge h (hg.resolve_left (by exact fun a => a h2)) ht h2
      (by simpa [h2] using hi)
  exact cliqueInterval_noEdge h hn ht h2 (by simpa [h2] using hi)

/-- At even total order at least fourteen, the matching theorem and the
spanning D construction give the upper bound without a triple. -/
theorem spanningEvenNoTriple (h : IsMixed F) (hs : F.sum = 2*m)
    (h2 : 2 ∈ F) (h3 : 3 ∉ F) (hm : 7 ≤ m) :
    antiRamsey F.sum F = mixedValue F.sum F := by
  apply Nat.le_antisymm _ (classification_lower F.sum F h (Nat.le_refl _))
  have hc := monotoneAR (heldEdge h2 hs) (n := 2*m) (by simp [D];omega)
  have hm' : 3 ≤ m := by omega
  have hu := Nat.le_trans hc (spanningD hm')
  rw [matchingSpanning hm'] at hu
  have := (matchComparison hm' (Nat.le_refl _)).1.mpr (by unfold twiceT;omega)
  rw [mixedValue_spanning h2,hs]
  simp only [h3,ite_false]
  change antiRamsey (2*m) F ≤ K m + 1
  omega

end
end MixedForest
