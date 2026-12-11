module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R111N489L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR111N491L2 : HammingKernelLiteWindow.rowBlock 111 491 2 = true := by
  decide +kernel

#print axioms checkedLiteR111N491L2
