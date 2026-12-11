module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R139N601L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR139N603L2 : HammingKernelLiteWindow.rowBlock 139 603 2 = true := by
  decide +kernel

#print axioms checkedLiteR139N603L2
