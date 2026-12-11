module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R29N123L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR29N125L2 : HammingKernelLiteWindow.rowBlock 29 125 2 = true := by
  decide +kernel

#print axioms checkedLiteR29N125L2
