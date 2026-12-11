module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R200N870L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR200N872L2 : HammingKernelLiteWindow.rowBlock 200 872 2 = true := by
  decide +kernel

#print axioms checkedLiteR200N872L2
