import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart50_4 : sharedBalancedCheckBlock 50 4 = true := by native_decide
theorem exactFinitePart50_4 : finiteQutritCheckBlock 50 4 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart50_4
#print axioms exactFinitePart50_4
