module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R58N254L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR58N256L2 : HammingKernelLiteWindow.rowBlock 58 256 2 = true := by
  decide +kernel

#print axioms checkedLiteR58N256L2
