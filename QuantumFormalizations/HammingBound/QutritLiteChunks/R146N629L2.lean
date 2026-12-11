module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R146N627L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR146N629L2 : HammingKernelLiteWindow.rowBlock 146 629 2 = true := by
  decide +kernel

#print axioms checkedLiteR146N629L2
