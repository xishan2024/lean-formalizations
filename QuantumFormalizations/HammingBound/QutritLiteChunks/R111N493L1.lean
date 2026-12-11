module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R111N491L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR111N493L1 : HammingKernelLiteWindow.rowBlock 111 493 1 = true := by
  decide +kernel

#print axioms checkedLiteR111N493L1
