module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R144N610L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR144N612L2 : HammingKernelLiteWindow.rowBlock 144 612 2 = true := by
  decide +kernel

#print axioms checkedLiteR144N612L2
