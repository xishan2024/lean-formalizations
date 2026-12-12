module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR119N517L2 : HammingKernelLiteWindow.rowBlock 119 517 2 = true := by
  decide +kernel

#print axioms checkedLiteR119N517L2
