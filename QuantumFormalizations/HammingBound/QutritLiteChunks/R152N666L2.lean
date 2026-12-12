module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR152N666L2 : HammingKernelLiteWindow.rowBlock 152 666 2 = true := by
  decide +kernel

#print axioms checkedLiteR152N666L2
