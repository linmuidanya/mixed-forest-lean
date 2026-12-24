import MixedForest.FirstHosts

/-! Applications of the theorem to exact graph-coloring extrema. -/

namespace MixedForest
open EvenForest

example : antiRamsey 5 [3, 2] = 2 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 6 [3, 2] = 2 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 7 [3, 4] = 11 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 7 [5, 2] = 8 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 8 [5, 2] = 9 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 9 [7, 2] = 17 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 9 [3, 4, 2] = 16 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 9 [5, 2, 2] = 17 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 10 [7, 2] = 19 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 10 [5, 2, 2] = 18 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 20 [7, 4] = 56 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 20 [3, 4, 4] = 55 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 12 [5, 5, 2] = 38 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 13 [5, 5, 2] = 37 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : antiRamsey 108 [9, 3, 5, 4, 2, 4, 7, 5, 3, 9, 3] = 2038 := by
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

example : deletionTuran 12 [5, 5, 2] = 36 := by
  exact deletionTuran_spanning (F := [5,5,2]) (by simp [IsMixed]) (by decide) (by decide)

example : deletionTuran 13 [5, 5, 2] = 36 := by
  rw [deletionTuran_mixed _ _ (by simp [IsMixed]) (by decide)]
  rw [antiRamsey_mixed _ _ (by simp [IsMixed]) (by decide)]
  decide

end MixedForest
