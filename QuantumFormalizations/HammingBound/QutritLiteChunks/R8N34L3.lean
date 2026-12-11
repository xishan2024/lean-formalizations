module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R7N30L3
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR8N34L3 : HammingKernelLiteWindow.rowBlock 8 34 3 = true := by
  decide +kernel

#print axioms checkedLiteR8N34L3
