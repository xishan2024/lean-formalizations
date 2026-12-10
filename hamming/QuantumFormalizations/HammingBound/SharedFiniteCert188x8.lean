import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart188_8 : sharedBalancedCheckBlock 188 8 = true := by native_decide
theorem exactFinitePart188_8 : finiteQutritCheckBlock 188 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart188_8
#print axioms exactFinitePart188_8
