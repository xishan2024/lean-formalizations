module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R208N901L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR208N903L2 : HammingKernelLiteWindow.rowBlock 208 903 2 = true := by
  decide +kernel

#print axioms checkedLiteR208N903L2
