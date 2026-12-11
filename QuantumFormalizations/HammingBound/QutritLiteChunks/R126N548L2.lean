module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R126N546L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR126N548L2 : HammingKernelLiteWindow.rowBlock 126 548 2 = true := by
  decide +kernel

#print axioms checkedLiteR126N548L2
