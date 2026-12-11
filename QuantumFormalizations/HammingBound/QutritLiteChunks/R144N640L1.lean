module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R144N638L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR144N640L1 : HammingKernelLiteWindow.rowBlock 144 640 1 = true := by
  decide +kernel

#print axioms checkedLiteR144N640L1
