module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR98N425L1 : HammingKernelLiteWindow.rowBlock 98 425 1 = true := by
  decide +kernel

#print axioms checkedLiteR98N425L1
