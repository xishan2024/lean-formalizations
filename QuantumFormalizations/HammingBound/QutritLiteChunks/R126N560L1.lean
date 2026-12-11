module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R126N558L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR126N560L1 : HammingKernelLiteWindow.rowBlock 126 560 1 = true := by
  decide +kernel

#print axioms checkedLiteR126N560L1
