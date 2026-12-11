module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R126N560L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR127N538L2 : HammingKernelLiteWindow.rowBlock 127 538 2 = true := by
  decide +kernel

#print axioms checkedLiteR127N538L2
