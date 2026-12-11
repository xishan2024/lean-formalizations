module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R100N436L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR100N438L2 : HammingKernelLiteWindow.rowBlock 100 438 2 = true := by
  decide +kernel

#print axioms checkedLiteR100N438L2
