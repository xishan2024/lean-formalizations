module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R118N522L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR118N524L1 : HammingKernelLiteWindow.rowBlock 118 524 1 = true := by
  decide +kernel

#print axioms checkedLiteR118N524L1
