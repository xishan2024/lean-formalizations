module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R133N578L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR133N580L2 : HammingKernelLiteWindow.rowBlock 133 580 2 = true := by
  decide +kernel

#print axioms checkedLiteR133N580L2
