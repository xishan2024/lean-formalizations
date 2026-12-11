module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R80N342L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR80N343L1 : HammingKernelLiteWindow.rowBlock 80 343 1 = true := by
  decide +kernel

#print axioms checkedLiteR80N343L1
