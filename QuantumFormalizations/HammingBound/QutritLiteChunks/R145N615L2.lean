module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R144N640L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR145N615L2 : HammingKernelLiteWindow.rowBlock 145 615 2 = true := by
  decide +kernel

#print axioms checkedLiteR145N615L2
