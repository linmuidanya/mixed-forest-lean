import MixedForest.TableRule
namespace MixedForest
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem verified7 : rowVerified 7 := by unfold rowVerified; decide +kernel

theorem verified11 : rowVerified 11 := by unfold rowVerified; decide +kernel

theorem verified15 : rowVerified 15 := by unfold rowVerified; decide +kernel

theorem verified19 : rowVerified 19 := by unfold rowVerified; decide +kernel

theorem verified23 : rowVerified 23 := by unfold rowVerified; decide +kernel

theorem verified27 : rowVerified 27 := by unfold rowVerified; decide +kernel

theorem verified31 : rowVerified 31 := by unfold rowVerified; decide +kernel

theorem verified35 : rowVerified 35 := by unfold rowVerified; decide +kernel

theorem verified39 : rowVerified 39 := by unfold rowVerified; decide +kernel

end MixedForest
