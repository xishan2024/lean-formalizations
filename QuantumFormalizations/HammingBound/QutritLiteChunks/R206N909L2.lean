module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R206N907L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR206N909L2 : HammingKernelLiteWindow.rowBlock 206 909 2 = true := by
  decide +kernel

#print axioms checkedLiteR206N909L2
