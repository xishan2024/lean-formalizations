module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R33N140L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR33N142L2 : HammingKernelLiteWindow.rowBlock 33 142 2 = true := by
  decide +kernel

#print axioms checkedLiteR33N142L2
