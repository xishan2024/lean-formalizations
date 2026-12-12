module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR183N776L2 : HammingKernelLiteWindow.rowBlock 183 776 2 = true := by
  decide +kernel

#print axioms checkedLiteR183N776L2
