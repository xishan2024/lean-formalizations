module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R55N243L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR55N245L1 : HammingKernelLiteWindow.rowBlock 55 245 1 = true := by
  decide +kernel

#print axioms checkedLiteR55N245L1
