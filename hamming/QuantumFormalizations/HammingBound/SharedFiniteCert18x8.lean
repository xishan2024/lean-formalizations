import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart18_8 : sharedBalancedCheckBlock 18 8 = true := by native_decide
theorem exactFinitePart18_8 : finiteQutritCheckBlock 18 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart18_8
#print axioms exactFinitePart18_8
