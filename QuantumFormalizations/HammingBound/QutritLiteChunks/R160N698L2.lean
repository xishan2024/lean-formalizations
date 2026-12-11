module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R160N696L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR160N698L2 : HammingKernelLiteWindow.rowBlock 160 698 2 = true := by
  decide +kernel

#print axioms checkedLiteR160N698L2
