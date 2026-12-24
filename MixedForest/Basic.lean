import EvenForest.Basic

namespace MixedForest

def IsMixed (orders : List Nat) : Prop :=
  (∀ k ∈ orders, 2 ≤ k) ∧
  (∃ k ∈ orders, k % 2 = 1) ∧ (∃ k ∈ orders, k % 2 = 0)

def matchingBudget : List Nat → Nat
  | [] => 0
  | k :: ks => k / 2 + matchingBudget ks

def oddCount : List Nat → Nat
  | [] => 0
  | k :: ks => k % 2 + oddCount ks

def evenCount : List Nat → Nat
  | [] => 0
  | k :: ks => (1 - k % 2) + evenCount ks

def splitValue (n b : Nat) : Nat :=
  b * n - EvenForest.chooseTwo (b + 1)

/-- The proposed value on mixed orders with total order at most the host order. -/
def mixedValue (n : Nat) (orders : List Nat) : Nat :=
  let N := orders.sum
  let b := matchingBudget orders - 2
  let hasEdge := orders.contains 2
  let η := if evenCount orders = 1 then 1 else 0
  if hasEdge && n == N then
    EvenForest.chooseTwo (N - 3) + 1 + (if orders.contains 3 then 0 else 1)
  else
    max (EvenForest.chooseTwo (N - 2 - (if hasEdge then 1 else 0)) + 1)
      (splitValue n b + 1 + η)

/-- Target proposition, not a Lean proof of the classification. -/
def MixedClassification : Prop :=
  ∀ (n : Nat) (orders : List Nat), IsMixed orders → orders.sum ≤ n →
    EvenForest.antiRamsey n orders = mixedValue n orders

theorem sum_eq_twice_budget_add_oddCount (orders : List Nat) :
    orders.sum = 2 * matchingBudget orders + oddCount orders := by
  induction orders with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.sum_cons, matchingBudget, oddCount]
    omega

/-- List arithmetic for replacing one odd component and a literal edge
by one even component. This does not assert any rainbow switching lemma. -/
theorem fold_budget (a : Nat) (tail : List Nat) :
    matchingBudget ((2 * a + 1) :: 2 :: tail) =
      matchingBudget ((2 * a + 2) :: tail) := by
  simp only [matchingBudget]
  omega

theorem fold_order (a : Nat) (tail : List Nat) :
    ((2 * a + 1) :: 2 :: tail).sum = ((2 * a + 2) :: tail).sum + 1 := by
  simp only [List.sum_cons]
  omega

theorem fold_odd_count (a : Nat) (tail : List Nat) :
    oddCount ((2 * a + 1) :: 2 :: tail) =
      oddCount ((2 * a + 2) :: tail) + 1 := by
  simp only [oddCount]
  omega

theorem fold_even_count (a : Nat) (tail : List Nat) :
    evenCount ((2 * a + 1) :: 2 :: tail) =
      evenCount ((2 * a + 2) :: tail) := by
  simp only [evenCount]
  omega

end MixedForest
