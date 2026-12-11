module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R93N403L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR93N404L1 : HammingKernelLiteWindow.rowBlock 93 404 1 = true := by
  decide +kernel

#print axioms checkedLiteR93N404L1
