import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart26_8 : sharedBalancedCheckBlock 26 8 = true := by native_decide
theorem exactFinitePart26_8 : finiteQutritCheckBlock 26 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart26_8
#print axioms exactFinitePart26_8
