module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R219N950L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR219N952L2 : HammingKernelLiteWindow.rowBlock 219 952 2 = true := by
  decide +kernel

#print axioms checkedLiteR219N952L2
