module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR111N487L2 : HammingKernelLiteWindow.rowBlock 111 487 2 = true := by
  decide +kernel

#print axioms checkedLiteR111N487L2
