module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R112N497L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR113N479L2 : HammingKernelLiteWindow.rowBlock 113 479 2 = true := by
  decide +kernel

#print axioms checkedLiteR113N479L2
