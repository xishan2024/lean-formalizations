module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R198N853L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR198N855L2 : HammingKernelLiteWindow.rowBlock 198 855 2 = true := by
  decide +kernel

#print axioms checkedLiteR198N855L2
