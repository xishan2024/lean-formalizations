module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R39N168L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR39N170L2 : HammingKernelLiteWindow.rowBlock 39 170 2 = true := by
  decide +kernel

#print axioms checkedLiteR39N170L2
