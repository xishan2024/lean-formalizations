module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R34N149L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR34N151L1 : HammingKernelLiteWindow.rowBlock 34 151 1 = true := by
  decide +kernel

#print axioms checkedLiteR34N151L1
