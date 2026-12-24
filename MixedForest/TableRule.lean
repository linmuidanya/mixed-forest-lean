import MixedForest.ContactTest

namespace MixedForest

/-- The computed assertion for one odd count, both even flags and all remaining budgets. -/
def rowVerified (q : Nat) : Prop := gateRange q (2 * q) (6 * q) = true

end MixedForest
