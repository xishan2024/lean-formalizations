module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R5N22L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR6N26L2 : HammingKernelLiteWindow.rowBlock 6 26 2 = true := by
  decide +kernel

#print axioms checkedLiteR6N26L2
