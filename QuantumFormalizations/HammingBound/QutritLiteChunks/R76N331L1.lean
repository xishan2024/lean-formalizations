module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R76N330L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR76N331L1 : HammingKernelLiteWindow.rowBlock 76 331 1 = true := by
  decide +kernel

#print axioms checkedLiteR76N331L1
