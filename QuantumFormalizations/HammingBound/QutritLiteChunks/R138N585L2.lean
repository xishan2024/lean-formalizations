module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R137N609L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR138N585L2 : HammingKernelLiteWindow.rowBlock 138 585 2 = true := by
  decide +kernel

#print axioms checkedLiteR138N585L2
