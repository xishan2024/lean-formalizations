module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R185N818L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR185N820L2 : HammingKernelLiteWindow.rowBlock 185 820 2 = true := by
  decide +kernel

#print axioms checkedLiteR185N820L2
