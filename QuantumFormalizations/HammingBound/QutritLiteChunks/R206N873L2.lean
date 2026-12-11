module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R205N911L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR206N873L2 : HammingKernelLiteWindow.rowBlock 206 873 2 = true := by
  decide +kernel

#print axioms checkedLiteR206N873L2
