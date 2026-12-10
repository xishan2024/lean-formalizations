import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart223_2 : sharedBalancedCheckBlock 223 2 = true := by native_decide
theorem exactFinitePart223_2 : finiteQutritCheckBlock 223 2 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart223_2
#print axioms exactFinitePart223_2
