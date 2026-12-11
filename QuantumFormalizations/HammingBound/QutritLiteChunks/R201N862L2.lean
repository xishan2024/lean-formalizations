module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R201N860L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR201N862L2 : HammingKernelLiteWindow.rowBlock 201 862 2 = true := by
  decide +kernel

#print axioms checkedLiteR201N862L2
