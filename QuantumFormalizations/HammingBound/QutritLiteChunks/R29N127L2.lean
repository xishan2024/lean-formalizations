module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R29N125L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR29N127L2 : HammingKernelLiteWindow.rowBlock 29 127 2 = true := by
  decide +kernel

#print axioms checkedLiteR29N127L2
