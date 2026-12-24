import MixedForest.TableRule
namespace MixedForest
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem verified8 : rowVerified 8 := by unfold rowVerified; decide +kernel

theorem verified12 : rowVerified 12 := by unfold rowVerified; decide +kernel

theorem verified16 : rowVerified 16 := by unfold rowVerified; decide +kernel

theorem verified20 : rowVerified 20 := by unfold rowVerified; decide +kernel

theorem verified24 : rowVerified 24 := by unfold rowVerified; decide +kernel

theorem verified28 : rowVerified 28 := by unfold rowVerified; decide +kernel

theorem verified32 : rowVerified 32 := by unfold rowVerified; decide +kernel

theorem verified36 : rowVerified 36 := by unfold rowVerified; decide +kernel

end MixedForest
