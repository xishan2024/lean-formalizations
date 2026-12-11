module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R41N182L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR42N178L2 : HammingKernelLiteWindow.rowBlock 42 178 2 = true := by
  decide +kernel

#print axioms checkedLiteR42N178L2
