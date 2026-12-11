module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R123N547L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR124N526L2 : HammingKernelLiteWindow.rowBlock 124 526 2 = true := by
  decide +kernel

#print axioms checkedLiteR124N526L2
