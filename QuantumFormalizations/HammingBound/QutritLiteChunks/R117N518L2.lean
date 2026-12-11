module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R117N516L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR117N518L2 : HammingKernelLiteWindow.rowBlock 117 518 2 = true := by
  decide +kernel

#print axioms checkedLiteR117N518L2
