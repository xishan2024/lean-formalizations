module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R137N595L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR137N597L2 : HammingKernelLiteWindow.rowBlock 137 597 2 = true := by
  decide +kernel

#print axioms checkedLiteR137N597L2
