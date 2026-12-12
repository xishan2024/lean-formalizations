module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR101N438L2 : HammingKernelLiteWindow.rowBlock 101 438 2 = true := by
  decide +kernel

#print axioms checkedLiteR101N438L2
