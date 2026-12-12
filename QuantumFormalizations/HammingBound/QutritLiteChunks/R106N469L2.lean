module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR106N469L2 : HammingKernelLiteWindow.rowBlock 106 469 2 = true := by
  decide +kernel

#print axioms checkedLiteR106N469L2
