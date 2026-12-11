module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R205N909L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR205N911L1 : HammingKernelLiteWindow.rowBlock 205 911 1 = true := by
  decide +kernel

#print axioms checkedLiteR205N911L1
