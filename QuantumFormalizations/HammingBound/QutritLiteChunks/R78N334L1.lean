module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R78N333L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR78N334L1 : HammingKernelLiteWindow.rowBlock 78 334 1 = true := by
  decide +kernel

#print axioms checkedLiteR78N334L1
