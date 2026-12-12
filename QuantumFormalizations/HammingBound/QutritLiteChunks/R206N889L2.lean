module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR206N889L2 : HammingKernelLiteWindow.rowBlock 206 889 2 = true := by
  decide +kernel

#print axioms checkedLiteR206N889L2
