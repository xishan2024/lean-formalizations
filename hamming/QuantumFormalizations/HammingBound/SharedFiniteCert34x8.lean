import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart34_8 : sharedBalancedCheckBlock 34 8 = true := by native_decide
theorem exactFinitePart34_8 : finiteQutritCheckBlock 34 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart34_8
#print axioms exactFinitePart34_8
