module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R155N687L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR155N689L1 : HammingKernelLiteWindow.rowBlock 155 689 1 = true := by
  decide +kernel

#print axioms checkedLiteR155N689L1
