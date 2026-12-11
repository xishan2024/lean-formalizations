module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R129N557L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR129N559L2 : HammingKernelLiteWindow.rowBlock 129 559 2 = true := by
  decide +kernel

#print axioms checkedLiteR129N559L2
