module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR180N765L2 : HammingKernelLiteWindow.rowBlock 180 765 2 = true := by
  decide +kernel

#print axioms checkedLiteR180N765L2
