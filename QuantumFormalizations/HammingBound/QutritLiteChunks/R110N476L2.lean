module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R110N474L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR110N476L2 : HammingKernelLiteWindow.rowBlock 110 476 2 = true := by
  decide +kernel

#print axioms checkedLiteR110N476L2
