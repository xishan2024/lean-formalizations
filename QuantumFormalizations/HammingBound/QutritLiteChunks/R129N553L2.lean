module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R129N551L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR129N553L2 : HammingKernelLiteWindow.rowBlock 129 553 2 = true := by
  decide +kernel

#print axioms checkedLiteR129N553L2
