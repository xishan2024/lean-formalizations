module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R58N258L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR59N250L2 : HammingKernelLiteWindow.rowBlock 59 250 2 = true := by
  decide +kernel

#print axioms checkedLiteR59N250L2
