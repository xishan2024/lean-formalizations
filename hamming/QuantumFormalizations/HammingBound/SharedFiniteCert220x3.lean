import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart220_3 : sharedBalancedCheckBlock 220 3 = true := by native_decide
theorem exactFinitePart220_3 : finiteQutritCheckBlock 220 3 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart220_3
#print axioms exactFinitePart220_3
