import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart56_2 : sharedBalancedCheckBlock 56 2 = true := by native_decide
theorem exactFinitePart56_2 : finiteQutritCheckBlock 56 2 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart56_2
#print axioms exactFinitePart56_2
