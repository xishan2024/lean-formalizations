module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR162N715L2 : HammingKernelLiteWindow.rowBlock 162 715 2 = true := by
  decide +kernel

#print axioms checkedLiteR162N715L2
