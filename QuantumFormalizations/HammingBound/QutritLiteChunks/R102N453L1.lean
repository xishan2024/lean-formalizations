module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R102N451L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR102N453L1 : HammingKernelLiteWindow.rowBlock 102 453 1 = true := by
  decide +kernel

#print axioms checkedLiteR102N453L1
