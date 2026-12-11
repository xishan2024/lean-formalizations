module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R57N254L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR58N246L2 : HammingKernelLiteWindow.rowBlock 58 246 2 = true := by
  decide +kernel

#print axioms checkedLiteR58N246L2
