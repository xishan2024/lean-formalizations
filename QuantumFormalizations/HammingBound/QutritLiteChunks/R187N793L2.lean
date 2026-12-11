module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R186N826L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR187N793L2 : HammingKernelLiteWindow.rowBlock 187 793 2 = true := by
  decide +kernel

#print axioms checkedLiteR187N793L2
