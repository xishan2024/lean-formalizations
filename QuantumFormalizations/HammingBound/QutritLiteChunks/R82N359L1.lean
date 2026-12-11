module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R82N358L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR82N359L1 : HammingKernelLiteWindow.rowBlock 82 359 1 = true := by
  decide +kernel

#print axioms checkedLiteR82N359L1
