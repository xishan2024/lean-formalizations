module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R6N26L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR7N30L3 : HammingKernelLiteWindow.rowBlock 7 30 3 = true := by
  decide +kernel

#print axioms checkedLiteR7N30L3
