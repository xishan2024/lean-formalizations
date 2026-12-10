import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart98_2 : sharedBalancedCheckBlock 98 2 = true := by native_decide
theorem exactFinitePart98_2 : finiteQutritCheckBlock 98 2 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart98_2
#print axioms exactFinitePart98_2
