module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R117N514L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR117N516L2 : HammingKernelLiteWindow.rowBlock 117 516 2 = true := by
  decide +kernel

#print axioms checkedLiteR117N516L2
