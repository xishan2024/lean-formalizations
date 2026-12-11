module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R66N292L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR66N294L1 : HammingKernelLiteWindow.rowBlock 66 294 1 = true := by
  decide +kernel

#print axioms checkedLiteR66N294L1
