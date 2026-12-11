module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R116N514L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR116N516L1 : HammingKernelLiteWindow.rowBlock 116 516 1 = true := by
  decide +kernel

#print axioms checkedLiteR116N516L1
