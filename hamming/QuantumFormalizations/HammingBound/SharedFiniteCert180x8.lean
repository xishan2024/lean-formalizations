import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart180_8 : sharedBalancedCheckBlock 180 8 = true := by native_decide
theorem exactFinitePart180_8 : finiteQutritCheckBlock 180 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart180_8
#print axioms exactFinitePart180_8
