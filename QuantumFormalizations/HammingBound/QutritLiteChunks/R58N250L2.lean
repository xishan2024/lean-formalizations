module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R58N248L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR58N250L2 : HammingKernelLiteWindow.rowBlock 58 250 2 = true := by
  decide +kernel

#print axioms checkedLiteR58N250L2
