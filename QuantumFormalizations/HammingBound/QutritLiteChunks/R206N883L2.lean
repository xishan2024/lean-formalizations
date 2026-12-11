module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R206N881L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR206N883L2 : HammingKernelLiteWindow.rowBlock 206 883 2 = true := by
  decide +kernel

#print axioms checkedLiteR206N883L2
