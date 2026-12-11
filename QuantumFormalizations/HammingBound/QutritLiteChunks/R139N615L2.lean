module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R139N613L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR139N615L2 : HammingKernelLiteWindow.rowBlock 139 615 2 = true := by
  decide +kernel

#print axioms checkedLiteR139N615L2
