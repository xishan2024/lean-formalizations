module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R131N569L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR131N571L2 : HammingKernelLiteWindow.rowBlock 131 571 2 = true := by
  decide +kernel

#print axioms checkedLiteR131N571L2
