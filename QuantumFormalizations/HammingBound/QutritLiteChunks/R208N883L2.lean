module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R208N881L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR208N883L2 : HammingKernelLiteWindow.rowBlock 208 883 2 = true := by
  decide +kernel

#print axioms checkedLiteR208N883L2
