module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R205N877L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR205N879L2 : HammingKernelLiteWindow.rowBlock 205 879 2 = true := by
  decide +kernel

#print axioms checkedLiteR205N879L2
