module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R55N241L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR55N243L2 : HammingKernelLiteWindow.rowBlock 55 243 2 = true := by
  decide +kernel

#print axioms checkedLiteR55N243L2
