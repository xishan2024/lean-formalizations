module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R71N312L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR71N313L1 : HammingKernelLiteWindow.rowBlock 71 313 1 = true := by
  decide +kernel

#print axioms checkedLiteR71N313L1
