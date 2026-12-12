module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR123N545L2 : HammingKernelLiteWindow.rowBlock 123 545 2 = true := by
  decide +kernel

#print axioms checkedLiteR123N545L2
