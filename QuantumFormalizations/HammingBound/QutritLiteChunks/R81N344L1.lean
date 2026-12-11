module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R80N356L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR81N344L1 : HammingKernelLiteWindow.rowBlock 81 344 1 = true := by
  decide +kernel

#print axioms checkedLiteR81N344L1
