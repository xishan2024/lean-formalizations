module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R130N577L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR131N555L2 : HammingKernelLiteWindow.rowBlock 131 555 2 = true := by
  decide +kernel

#print axioms checkedLiteR131N555L2
