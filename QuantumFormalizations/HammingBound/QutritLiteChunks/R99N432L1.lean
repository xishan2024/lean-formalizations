module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R99N431L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR99N432L1 : HammingKernelLiteWindow.rowBlock 99 432 1 = true := by
  decide +kernel

#print axioms checkedLiteR99N432L1
