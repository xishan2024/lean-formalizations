import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart212_8 : sharedBalancedCheckBlock 212 8 = true := by native_decide
theorem exactFinitePart212_8 : finiteQutritCheckBlock 212 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart212_8
#print axioms exactFinitePart212_8
