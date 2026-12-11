module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R80N352L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR80N353L1 : HammingKernelLiteWindow.rowBlock 80 353 1 = true := by
  decide +kernel

#print axioms checkedLiteR80N353L1
