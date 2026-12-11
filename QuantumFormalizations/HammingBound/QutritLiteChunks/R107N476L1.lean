module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R107N474L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR107N476L1 : HammingKernelLiteWindow.rowBlock 107 476 1 = true := by
  decide +kernel

#print axioms checkedLiteR107N476L1
