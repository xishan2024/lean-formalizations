import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart10_8 : sharedBalancedCheckBlock 10 8 = true := by native_decide
theorem exactFinitePart10_8 : finiteQutritCheckBlock 10 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart10_8
#print axioms exactFinitePart10_8
