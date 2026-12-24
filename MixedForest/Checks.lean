import MixedForest.Basic

namespace MixedForest

/- These test the formula, not the graph-theoretic equality. -/
example : mixedValue 9 [7, 2] = 17 := by decide
example : mixedValue 9 [3, 4, 2] = 16 := by decide
example : mixedValue 9 [5, 2, 2] = 17 := by decide
example : mixedValue 10 [7, 2] = 19 := by decide
example : mixedValue 10 [5, 2, 2] = 18 := by decide
example : mixedValue 20 [7, 4] = 56 := by decide
example : mixedValue 20 [3, 4, 4] = 55 := by decide
example : mixedValue 12 [5, 5, 2] = 38 := by decide
example : mixedValue 13 [5, 5, 2] = 37 := by decide

end MixedForest
