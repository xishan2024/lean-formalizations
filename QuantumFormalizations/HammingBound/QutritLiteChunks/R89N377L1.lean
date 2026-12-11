module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R88N391L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR89N377L1 : HammingKernelLiteWindow.rowBlock 89 377 1 = true := by
  decide +kernel

#print axioms checkedLiteR89N377L1
