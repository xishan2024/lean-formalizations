module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R142N608L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR142N610L2 : HammingKernelLiteWindow.rowBlock 142 610 2 = true := by
  decide +kernel

#print axioms checkedLiteR142N610L2
