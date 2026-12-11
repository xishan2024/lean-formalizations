module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R190N843L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR191N809L2 : HammingKernelLiteWindow.rowBlock 191 809 2 = true := by
  decide +kernel

#print axioms checkedLiteR191N809L2
