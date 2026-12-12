module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR95N413L1 : HammingKernelLiteWindow.rowBlock 95 413 1 = true := by
  decide +kernel

#print axioms checkedLiteR95N413L1
