module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R112N493L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR112N495L2 : HammingKernelLiteWindow.rowBlock 112 495 2 = true := by
  decide +kernel

#print axioms checkedLiteR112N495L2
