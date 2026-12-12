module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR128N569L1 : HammingKernelLiteWindow.rowBlock 128 569 1 = true := by
  decide +kernel

#print axioms checkedLiteR128N569L1
