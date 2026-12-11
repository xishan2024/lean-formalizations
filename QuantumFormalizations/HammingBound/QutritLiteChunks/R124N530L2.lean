module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R124N528L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR124N530L2 : HammingKernelLiteWindow.rowBlock 124 530 2 = true := by
  decide +kernel

#print axioms checkedLiteR124N530L2
