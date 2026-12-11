module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R100N442L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR100N444L2 : HammingKernelLiteWindow.rowBlock 100 444 2 = true := by
  decide +kernel

#print axioms checkedLiteR100N444L2
