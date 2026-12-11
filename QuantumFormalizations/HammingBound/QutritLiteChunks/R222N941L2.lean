module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R221N981L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR222N941L2 : HammingKernelLiteWindow.rowBlock 222 941 2 = true := by
  decide +kernel

#print axioms checkedLiteR222N941L2
