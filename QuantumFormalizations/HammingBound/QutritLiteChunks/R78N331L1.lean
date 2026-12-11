module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R77N342L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR78N331L1 : HammingKernelLiteWindow.rowBlock 78 331 1 = true := by
  decide +kernel

#print axioms checkedLiteR78N331L1
