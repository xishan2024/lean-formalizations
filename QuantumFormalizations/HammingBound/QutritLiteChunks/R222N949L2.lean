module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R222N947L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR222N949L2 : HammingKernelLiteWindow.rowBlock 222 949 2 = true := by
  decide +kernel

#print axioms checkedLiteR222N949L2
