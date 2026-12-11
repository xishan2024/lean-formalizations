module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R39N172L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR39N174L1 : HammingKernelLiteWindow.rowBlock 39 174 1 = true := by
  decide +kernel

#print axioms checkedLiteR39N174L1
