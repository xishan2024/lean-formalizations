module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R131N565L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR131N567L2 : HammingKernelLiteWindow.rowBlock 131 567 2 = true := by
  decide +kernel

#print axioms checkedLiteR131N567L2
