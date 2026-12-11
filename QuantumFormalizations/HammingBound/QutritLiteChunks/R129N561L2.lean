module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R129N559L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR129N561L2 : HammingKernelLiteWindow.rowBlock 129 561 2 = true := by
  decide +kernel

#print axioms checkedLiteR129N561L2
