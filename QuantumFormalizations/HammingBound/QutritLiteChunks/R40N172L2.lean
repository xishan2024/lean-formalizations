module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R40N170L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR40N172L2 : HammingKernelLiteWindow.rowBlock 40 172 2 = true := by
  decide +kernel

#print axioms checkedLiteR40N172L2
