import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart84_8 : sharedBalancedCheckBlock 84 8 = true := by native_decide
theorem exactFinitePart84_8 : finiteQutritCheckBlock 84 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart84_8
#print axioms exactFinitePart84_8
