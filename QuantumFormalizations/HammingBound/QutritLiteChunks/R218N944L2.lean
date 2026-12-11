module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R218N942L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR218N944L2 : HammingKernelLiteWindow.rowBlock 218 944 2 = true := by
  decide +kernel

#print axioms checkedLiteR218N944L2
