module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R112N487L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR112N489L2 : HammingKernelLiteWindow.rowBlock 112 489 2 = true := by
  decide +kernel

#print axioms checkedLiteR112N489L2
