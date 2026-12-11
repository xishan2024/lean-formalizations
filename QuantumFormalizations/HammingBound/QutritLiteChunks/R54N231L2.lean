module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R54N229L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR54N231L2 : HammingKernelLiteWindow.rowBlock 54 231 2 = true := by
  decide +kernel

#print axioms checkedLiteR54N231L2
