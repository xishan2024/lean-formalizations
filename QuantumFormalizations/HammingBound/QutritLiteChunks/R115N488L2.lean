module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R114N507L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR115N488L2 : HammingKernelLiteWindow.rowBlock 115 488 2 = true := by
  decide +kernel

#print axioms checkedLiteR115N488L2
