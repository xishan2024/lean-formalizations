module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R32N142L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR33N140L2 : HammingKernelLiteWindow.rowBlock 33 140 2 = true := by
  decide +kernel

#print axioms checkedLiteR33N140L2
