module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R89N384L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR89N385L1 : HammingKernelLiteWindow.rowBlock 89 385 1 = true := by
  decide +kernel

#print axioms checkedLiteR89N385L1
