import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart132_8 : sharedBalancedCheckBlock 132 8 = true := by native_decide
theorem exactFinitePart132_8 : finiteQutritCheckBlock 132 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart132_8
#print axioms exactFinitePart132_8
