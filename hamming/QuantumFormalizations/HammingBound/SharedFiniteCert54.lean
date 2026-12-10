import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart54_2 : sharedBalancedCheckBlock 54 2 = true := by native_decide
theorem exactFinitePart54_2 : finiteQutritCheckBlock 54 2 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart54_2
#print axioms exactFinitePart54_2
