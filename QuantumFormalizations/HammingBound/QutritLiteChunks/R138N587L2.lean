module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R138N585L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR138N587L2 : HammingKernelLiteWindow.rowBlock 138 587 2 = true := by
  decide +kernel

#print axioms checkedLiteR138N587L2
