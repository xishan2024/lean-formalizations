module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R144N624L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR144N626L2 : HammingKernelLiteWindow.rowBlock 144 626 2 = true := by
  decide +kernel

#print axioms checkedLiteR144N626L2
