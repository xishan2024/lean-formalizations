module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R146N647L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR146N649L1 : HammingKernelLiteWindow.rowBlock 146 649 1 = true := by
  decide +kernel

#print axioms checkedLiteR146N649L1
