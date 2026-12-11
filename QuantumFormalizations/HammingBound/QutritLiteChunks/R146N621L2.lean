module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R146N619L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR146N621L2 : HammingKernelLiteWindow.rowBlock 146 621 2 = true := by
  decide +kernel

#print axioms checkedLiteR146N621L2
