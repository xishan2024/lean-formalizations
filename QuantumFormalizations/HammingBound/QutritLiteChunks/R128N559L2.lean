module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR128N559L2 : HammingKernelLiteWindow.rowBlock 128 559 2 = true := by
  decide +kernel

#print axioms checkedLiteR128N559L2
