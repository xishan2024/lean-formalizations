module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR112N479L2 : HammingKernelLiteWindow.rowBlock 112 479 2 = true := by
  decide +kernel

#print axioms checkedLiteR112N479L2
