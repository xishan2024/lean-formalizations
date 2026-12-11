module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R38N169L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR39N166L2 : HammingKernelLiteWindow.rowBlock 39 166 2 = true := by
  decide +kernel

#print axioms checkedLiteR39N166L2
