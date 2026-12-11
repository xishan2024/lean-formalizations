module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R205N883L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR205N885L2 : HammingKernelLiteWindow.rowBlock 205 885 2 = true := by
  decide +kernel

#print axioms checkedLiteR205N885L2
