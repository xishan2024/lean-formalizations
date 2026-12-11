module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R19N81L5
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR20N85L5 : HammingKernelLiteWindow.rowBlock 20 85 5 = true := by
  decide +kernel

#print axioms checkedLiteR20N85L5
