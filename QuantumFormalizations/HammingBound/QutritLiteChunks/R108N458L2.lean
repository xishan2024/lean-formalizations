module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R107N476L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR108N458L2 : HammingKernelLiteWindow.rowBlock 108 458 2 = true := by
  decide +kernel

#print axioms checkedLiteR108N458L2
