module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R142N622L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR142N624L2 : HammingKernelLiteWindow.rowBlock 142 624 2 = true := by
  decide +kernel

#print axioms checkedLiteR142N624L2
