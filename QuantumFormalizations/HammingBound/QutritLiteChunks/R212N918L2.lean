module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R212N916L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR212N918L2 : HammingKernelLiteWindow.rowBlock 212 918 2 = true := by
  decide +kernel

#print axioms checkedLiteR212N918L2
