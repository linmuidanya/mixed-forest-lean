import MixedForest.TableRule
namespace MixedForest
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem verified10 : rowVerified 10 := by unfold rowVerified; decide +kernel

theorem verified14 : rowVerified 14 := by unfold rowVerified; decide +kernel

theorem verified18 : rowVerified 18 := by unfold rowVerified; decide +kernel

theorem verified22 : rowVerified 22 := by unfold rowVerified; decide +kernel

theorem verified26 : rowVerified 26 := by unfold rowVerified; decide +kernel

theorem verified30 : rowVerified 30 := by unfold rowVerified; decide +kernel

theorem verified34 : rowVerified 34 := by unfold rowVerified; decide +kernel

theorem verified38 : rowVerified 38 := by unfold rowVerified; decide +kernel

end MixedForest
