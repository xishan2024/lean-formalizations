module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R127N560L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR127N562L2 : HammingKernelLiteWindow.rowBlock 127 562 2 = true := by
  decide +kernel

#print axioms checkedLiteR127N562L2
