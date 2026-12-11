module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R119N529L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR120N509L2 : HammingKernelLiteWindow.rowBlock 120 509 2 = true := by
  decide +kernel

#print axioms checkedLiteR120N509L2
