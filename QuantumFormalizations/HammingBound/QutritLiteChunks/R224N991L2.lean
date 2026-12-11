module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N989L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR224N991L2 : HammingKernelLiteWindow.rowBlock 224 991 2 = true := by
  decide +kernel

#print axioms checkedLiteR224N991L2
