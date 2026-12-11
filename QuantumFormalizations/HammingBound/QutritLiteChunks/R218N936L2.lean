module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R218N934L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR218N936L2 : HammingKernelLiteWindow.rowBlock 218 936 2 = true := by
  decide +kernel

#print axioms checkedLiteR218N936L2
