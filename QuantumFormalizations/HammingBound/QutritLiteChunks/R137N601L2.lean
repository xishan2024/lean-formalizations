module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R137N599L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR137N601L2 : HammingKernelLiteWindow.rowBlock 137 601 2 = true := by
  decide +kernel

#print axioms checkedLiteR137N601L2
