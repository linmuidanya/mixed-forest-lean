import MixedForest.TableRule
namespace MixedForest
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem verified9 : rowVerified 9 := by unfold rowVerified; decide +kernel

theorem verified13 : rowVerified 13 := by unfold rowVerified; decide +kernel

theorem verified17 : rowVerified 17 := by unfold rowVerified; decide +kernel

theorem verified21 : rowVerified 21 := by unfold rowVerified; decide +kernel

theorem verified25 : rowVerified 25 := by unfold rowVerified; decide +kernel

theorem verified29 : rowVerified 29 := by unfold rowVerified; decide +kernel

theorem verified33 : rowVerified 33 := by unfold rowVerified; decide +kernel

theorem verified37 : rowVerified 37 := by unfold rowVerified; decide +kernel

end MixedForest
