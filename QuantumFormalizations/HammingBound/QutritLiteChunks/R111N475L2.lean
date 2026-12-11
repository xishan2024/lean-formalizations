module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R111N473L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR111N475L2 : HammingKernelLiteWindow.rowBlock 111 475 2 = true := by
  decide +kernel

#print axioms checkedLiteR111N475L2
