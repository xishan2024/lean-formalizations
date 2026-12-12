module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR186N798L2 : HammingKernelLiteWindow.rowBlock 186 798 2 = true := by
  decide +kernel

#print axioms checkedLiteR186N798L2
