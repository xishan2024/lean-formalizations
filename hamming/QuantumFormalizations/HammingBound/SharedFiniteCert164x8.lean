import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart164_8 : sharedBalancedCheckBlock 164 8 = true := by native_decide
theorem exactFinitePart164_8 : finiteQutritCheckBlock 164 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart164_8
#print axioms exactFinitePart164_8
