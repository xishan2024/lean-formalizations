module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R87N378L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR87N379L1 : HammingKernelLiteWindow.rowBlock 87 379 1 = true := by
  decide +kernel

#print axioms checkedLiteR87N379L1
