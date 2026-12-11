module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R197N851L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR197N853L2 : HammingKernelLiteWindow.rowBlock 197 853 2 = true := by
  decide +kernel

#print axioms checkedLiteR197N853L2
