module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R58N250L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR58N252L2 : HammingKernelLiteWindow.rowBlock 58 252 2 = true := by
  decide +kernel

#print axioms checkedLiteR58N252L2
