module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR102N433L2 : HammingKernelLiteWindow.rowBlock 102 433 2 = true := by
  decide +kernel

#print axioms checkedLiteR102N433L2
