module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R187N811L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR187N813L2 : HammingKernelLiteWindow.rowBlock 187 813 2 = true := by
  decide +kernel

#print axioms checkedLiteR187N813L2
