module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R76N323L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR76N324L1 : HammingKernelLiteWindow.rowBlock 76 324 1 = true := by
  decide +kernel

#print axioms checkedLiteR76N324L1
