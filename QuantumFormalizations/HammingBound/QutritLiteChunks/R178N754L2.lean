module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR178N754L2 : HammingKernelLiteWindow.rowBlock 178 754 2 = true := by
  decide +kernel

#print axioms checkedLiteR178N754L2
