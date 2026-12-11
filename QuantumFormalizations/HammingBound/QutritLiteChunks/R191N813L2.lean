module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R191N811L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR191N813L2 : HammingKernelLiteWindow.rowBlock 191 813 2 = true := by
  decide +kernel

#print axioms checkedLiteR191N813L2
