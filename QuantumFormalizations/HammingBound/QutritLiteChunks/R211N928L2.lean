module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R211N926L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR211N928L2 : HammingKernelLiteWindow.rowBlock 211 928 2 = true := by
  decide +kernel

#print axioms checkedLiteR211N928L2
