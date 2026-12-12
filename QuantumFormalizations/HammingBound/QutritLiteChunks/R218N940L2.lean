module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR218N940L2 : HammingKernelLiteWindow.rowBlock 218 940 2 = true := by
  decide +kernel

#print axioms checkedLiteR218N940L2
