import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart148_8 : sharedBalancedCheckBlock 148 8 = true := by native_decide
theorem exactFinitePart148_8 : finiteQutritCheckBlock 148 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart148_8
#print axioms exactFinitePart148_8
