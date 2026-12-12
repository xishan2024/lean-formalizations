module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR213N923L2 : HammingKernelLiteWindow.rowBlock 213 923 2 = true := by
  decide +kernel

#print axioms checkedLiteR213N923L2
