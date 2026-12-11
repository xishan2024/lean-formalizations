module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R137N585L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR137N587L2 : HammingKernelLiteWindow.rowBlock 137 587 2 = true := by
  decide +kernel

#print axioms checkedLiteR137N587L2
