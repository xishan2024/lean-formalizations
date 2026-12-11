module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R59N250L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR59N252L2 : HammingKernelLiteWindow.rowBlock 59 252 2 = true := by
  decide +kernel

#print axioms checkedLiteR59N252L2
