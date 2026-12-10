import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart100_8 : sharedBalancedCheckBlock 100 8 = true := by native_decide
theorem exactFinitePart100_8 : finiteQutritCheckBlock 100 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart100_8
#print axioms exactFinitePart100_8
