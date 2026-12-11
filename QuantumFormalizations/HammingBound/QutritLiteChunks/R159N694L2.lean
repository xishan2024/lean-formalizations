module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R159N692L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR159N694L2 : HammingKernelLiteWindow.rowBlock 159 694 2 = true := by
  decide +kernel

#print axioms checkedLiteR159N694L2
