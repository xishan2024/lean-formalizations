module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R84N362L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR84N363L1 : HammingKernelLiteWindow.rowBlock 84 363 1 = true := by
  decide +kernel

#print axioms checkedLiteR84N363L1
