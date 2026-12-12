module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR89N392L1 : HammingKernelLiteWindow.rowBlock 89 392 1 = true := by
  decide +kernel

#print axioms checkedLiteR89N392L1
