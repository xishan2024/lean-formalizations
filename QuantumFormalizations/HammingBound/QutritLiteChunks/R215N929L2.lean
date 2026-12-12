module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR215N929L2 : HammingKernelLiteWindow.rowBlock 215 929 2 = true := by
  decide +kernel

#print axioms checkedLiteR215N929L2
