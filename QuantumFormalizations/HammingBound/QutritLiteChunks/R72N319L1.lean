module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R72N318L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR72N319L1 : HammingKernelLiteWindow.rowBlock 72 319 1 = true := by
  decide +kernel

#print axioms checkedLiteR72N319L1
