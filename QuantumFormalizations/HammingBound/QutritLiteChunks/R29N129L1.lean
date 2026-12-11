module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R29N127L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR29N129L1 : HammingKernelLiteWindow.rowBlock 29 129 1 = true := by
  decide +kernel

#print axioms checkedLiteR29N129L1
