module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R32N140L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR32N142L2 : HammingKernelLiteWindow.rowBlock 32 142 2 = true := by
  decide +kernel

#print axioms checkedLiteR32N142L2
