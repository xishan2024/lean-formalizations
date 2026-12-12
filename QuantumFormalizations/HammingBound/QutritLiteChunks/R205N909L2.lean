module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR205N909L2 : HammingKernelLiteWindow.rowBlock 205 909 2 = true := by
  decide +kernel

#print axioms checkedLiteR205N909L2
