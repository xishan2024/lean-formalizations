module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR80N342L1 : HammingKernelLiteWindow.rowBlock 80 342 1 = true := by
  decide +kernel

#print axioms checkedLiteR80N342L1
