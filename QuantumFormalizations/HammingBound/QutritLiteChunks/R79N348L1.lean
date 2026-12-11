module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R79N347L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR79N348L1 : HammingKernelLiteWindow.rowBlock 79 348 1 = true := by
  decide +kernel

#print axioms checkedLiteR79N348L1
