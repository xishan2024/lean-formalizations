module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R155N675L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR155N677L2 : HammingKernelLiteWindow.rowBlock 155 677 2 = true := by
  decide +kernel

#print axioms checkedLiteR155N677L2
