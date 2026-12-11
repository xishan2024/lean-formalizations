module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R110N488L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR111N471L2 : HammingKernelLiteWindow.rowBlock 111 471 2 = true := by
  decide +kernel

#print axioms checkedLiteR111N471L2
