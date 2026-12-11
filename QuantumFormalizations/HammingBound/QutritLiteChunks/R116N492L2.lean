module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R115N510L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR116N492L2 : HammingKernelLiteWindow.rowBlock 116 492 2 = true := by
  decide +kernel

#print axioms checkedLiteR116N492L2
