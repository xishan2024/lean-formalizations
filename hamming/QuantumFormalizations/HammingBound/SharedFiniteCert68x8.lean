import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart68_8 : sharedBalancedCheckBlock 68 8 = true := by native_decide
theorem exactFinitePart68_8 : finiteQutritCheckBlock 68 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart68_8
#print axioms exactFinitePart68_8
