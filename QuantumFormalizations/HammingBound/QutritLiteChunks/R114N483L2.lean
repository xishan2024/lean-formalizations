module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R113N501L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR114N483L2 : HammingKernelLiteWindow.rowBlock 114 483 2 = true := by
  decide +kernel

#print axioms checkedLiteR114N483L2
