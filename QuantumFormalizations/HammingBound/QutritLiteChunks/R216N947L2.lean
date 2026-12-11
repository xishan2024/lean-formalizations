module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R216N945L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR216N947L2 : HammingKernelLiteWindow.rowBlock 216 947 2 = true := by
  decide +kernel

#print axioms checkedLiteR216N947L2
