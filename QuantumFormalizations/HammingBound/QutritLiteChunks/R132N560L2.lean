module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R131N581L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR132N560L2 : HammingKernelLiteWindow.rowBlock 132 560 2 = true := by
  decide +kernel

#print axioms checkedLiteR132N560L2
