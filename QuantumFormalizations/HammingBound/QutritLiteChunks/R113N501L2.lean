module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R113N499L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR113N501L2 : HammingKernelLiteWindow.rowBlock 113 501 2 = true := by
  decide +kernel

#print axioms checkedLiteR113N501L2
