import MixedForest.ThirdLeg

/-!
# The anti-Ramsey number of a mixed linear forest

Duo-Lei Wang, *Anti-Ramsey Numbers of Mixed Linear Forests*, Theorem 1.1.
A path order counts vertices. A literal edge is a component of order two.
Every statement below uses the maximum number of colors in an avoiding coloring.
-/

namespace MixedForest
open EvenForest

/-- The classification, with no restriction on the number or lengths of components
beyond the hypotheses in the original interface. -/
theorem mixedClassification : MixedClassification :=
  classification_iff_roof.mpr roofExclusion

/-- Theorem 1.1 as an equality for every admissible list and host. -/
theorem antiRamsey_mixed (n : Nat) (orders : List Nat) (h : IsMixed orders)
    (hn : orders.sum ≤ n) :
    EvenForest.antiRamsey n orders = mixedValue n orders :=
  mixedClassification n orders h hn

theorem classification_upper (n : Nat) (F : List Nat) (h : IsMixed F) (hn : F.sum ≤ n) :
    antiRamsey n F ≤ mixedValue n F :=
  Nat.le_of_eq (antiRamsey_mixed n F h hn)

/-- All hosts for a mixed forest without an isolated edge. -/
theorem antiRamsey_mixed_no_edge (n : Nat) (F : List Nat) (h : IsMixed F)
    (hn : F.sum ≤ n) (he : 2 ∉ F) :
    antiRamsey n F =
      max (chooseTwo (F.sum - 2) + 1)
        (splitValue n (matchingBudget F - 2) + 1 + (if evenCount F = 1 then 1 else 0)) := by
  rw [antiRamsey_mixed n F h hn, mixedValue_general (.inl he)]
  simp [he]

/-- A literal edge, with at least one unused host vertex. -/
theorem antiRamsey_mixed_edge (n : Nat) (F : List Nat) (h : IsMixed F)
    (hn : F.sum < n) (he : 2 ∈ F) :
    antiRamsey n F =
      max (chooseTwo (F.sum - 3) + 1)
        (splitValue n (matchingBudget F - 2) + 1 + (if evenCount F = 1 then 1 else 0)) := by
  rw [antiRamsey_mixed n F h (Nat.le_of_lt hn), mixedValue_general (.inr hn)]
  simp [he, Nat.sub_sub]

/-- The spanning exception for a literal edge depends on whether a triple occurs. -/
theorem antiRamsey_mixed_edge_spanning (F : List Nat) (h : IsMixed F) (he : 2 ∈ F) :
    antiRamsey F.sum F = chooseTwo (F.sum - 3) + 1 + (if 3 ∈ F then 0 else 1) := by
  rw [antiRamsey_mixed F.sum F h (Nat.le_refl _), mixedValue_spanning he]

/-- Every coloring above the value has an actual rainbow copy. -/
theorem mixed_forcing {n : Nat} (F : List Nat) (h : IsMixed F) (hn : F.sum ≤ n)
    (c : Coloring n) (hc : mixedValue n F < UsesColors c) :
    HasRainbowCopy c F := by
  apply Classical.byContradiction
  intro ha
  exact Nat.not_le_of_gt hc (arBound.mp (classification_upper n F h hn) c ha)

/-- The value is attained by a coloring without such a copy. -/
theorem mixed_extremal (n : Nat) (F : List Nat) (h : IsMixed F) (hn : F.sum ≤ n) :
    ∃ c : Coloring n, UsesColors c = mixedValue n F ∧ ¬HasRainbowCopy c F := by
  apply Classical.byContradiction
  intro ha
  have hp : 0 < mixedValue n F := by
    unfold mixedValue
    dsimp only
    split <;> omega
  have hu : antiRamsey n F ≤ mixedValue n F - 1 := by
    apply arBound.mpr
    intro c hc
    have hv := arBound.mp (classification_upper n F h hn) c hc
    have hne : UsesColors c ≠ mixedValue n F := fun he => ha ⟨c, he, hc⟩
    omega
  have := classification_lower n F h hn
  omega

end MixedForest
