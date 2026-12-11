module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R186N824L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR186N826L1 : HammingKernelLiteWindow.rowBlock 186 826 1 = true := by
  decide +kernel

#print axioms checkedLiteR186N826L1
