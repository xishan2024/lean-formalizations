module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R111N493L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR112N475L2 : HammingKernelLiteWindow.rowBlock 112 475 2 = true := by
  decide +kernel

#print axioms checkedLiteR112N475L2
