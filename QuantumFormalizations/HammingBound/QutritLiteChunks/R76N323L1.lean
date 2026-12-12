module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR76N323L1 : HammingKernelLiteWindow.rowBlock 76 323 1 = true := by
  decide +kernel

#print axioms checkedLiteR76N323L1
