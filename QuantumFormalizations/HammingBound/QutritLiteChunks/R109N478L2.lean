module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R109N476L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR109N478L2 : HammingKernelLiteWindow.rowBlock 109 478 2 = true := by
  decide +kernel

#print axioms checkedLiteR109N478L2
