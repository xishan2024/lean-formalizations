module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR192N846L2 : HammingKernelLiteWindow.rowBlock 192 846 2 = true := by
  decide +kernel

#print axioms checkedLiteR192N846L2
