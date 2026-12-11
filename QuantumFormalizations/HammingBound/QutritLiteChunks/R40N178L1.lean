module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R40N176L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR40N178L1 : HammingKernelLiteWindow.rowBlock 40 178 1 = true := by
  decide +kernel

#print axioms checkedLiteR40N178L1
