module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R109N478L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR109N480L2 : HammingKernelLiteWindow.rowBlock 109 480 2 = true := by
  decide +kernel

#print axioms checkedLiteR109N480L2
