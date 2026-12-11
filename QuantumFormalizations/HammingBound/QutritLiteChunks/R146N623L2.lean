module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R146N621L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR146N623L2 : HammingKernelLiteWindow.rowBlock 146 623 2 = true := by
  decide +kernel

#print axioms checkedLiteR146N623L2
