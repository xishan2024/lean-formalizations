module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R99N440L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR100N424L2 : HammingKernelLiteWindow.rowBlock 100 424 2 = true := by
  decide +kernel

#print axioms checkedLiteR100N424L2
