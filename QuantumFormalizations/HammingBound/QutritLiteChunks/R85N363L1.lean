module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R85N362L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR85N363L1 : HammingKernelLiteWindow.rowBlock 85 363 1 = true := by
  decide +kernel

#print axioms checkedLiteR85N363L1
