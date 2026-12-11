module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R52N229L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR52N231L1 : HammingKernelLiteWindow.rowBlock 52 231 1 = true := by
  decide +kernel

#print axioms checkedLiteR52N231L1
