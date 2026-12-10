import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart140_8 : sharedBalancedCheckBlock 140 8 = true := by native_decide
theorem exactFinitePart140_8 : finiteQutritCheckBlock 140 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart140_8
#print axioms exactFinitePart140_8
