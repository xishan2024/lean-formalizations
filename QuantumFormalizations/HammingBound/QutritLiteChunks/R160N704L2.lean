module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R160N702L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR160N704L2 : HammingKernelLiteWindow.rowBlock 160 704 2 = true := by
  decide +kernel

#print axioms checkedLiteR160N704L2
