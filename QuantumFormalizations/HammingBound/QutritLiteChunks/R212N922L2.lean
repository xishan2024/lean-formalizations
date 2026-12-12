module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR212N922L2 : HammingKernelLiteWindow.rowBlock 212 922 2 = true := by
  decide +kernel

#print axioms checkedLiteR212N922L2
