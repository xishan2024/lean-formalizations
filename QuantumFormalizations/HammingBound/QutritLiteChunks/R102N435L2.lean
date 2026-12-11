module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R102N433L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR102N435L2 : HammingKernelLiteWindow.rowBlock 102 435 2 = true := by
  decide +kernel

#print axioms checkedLiteR102N435L2
