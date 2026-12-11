module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R87N381L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR87N382L1 : HammingKernelLiteWindow.rowBlock 87 382 1 = true := by
  decide +kernel

#print axioms checkedLiteR87N382L1
