module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R114N497L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR114N499L2 : HammingKernelLiteWindow.rowBlock 114 499 2 = true := by
  decide +kernel

#print axioms checkedLiteR114N499L2
