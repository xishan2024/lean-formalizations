module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R159N704L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR159N706L2 : HammingKernelLiteWindow.rowBlock 159 706 2 = true := by
  decide +kernel

#print axioms checkedLiteR159N706L2
