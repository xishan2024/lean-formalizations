module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR131N557L2 : HammingKernelLiteWindow.rowBlock 131 557 2 = true := by
  decide +kernel

#print axioms checkedLiteR131N557L2
