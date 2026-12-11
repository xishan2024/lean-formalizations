module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R196N853L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR196N855L2 : HammingKernelLiteWindow.rowBlock 196 855 2 = true := by
  decide +kernel

#print axioms checkedLiteR196N855L2
