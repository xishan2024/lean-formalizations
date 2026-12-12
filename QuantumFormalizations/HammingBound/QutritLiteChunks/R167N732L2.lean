module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR167N732L2 : HammingKernelLiteWindow.rowBlock 167 732 2 = true := by
  decide +kernel

#print axioms checkedLiteR167N732L2
