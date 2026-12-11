module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R115N492L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR115N494L2 : HammingKernelLiteWindow.rowBlock 115 494 2 = true := by
  decide +kernel

#print axioms checkedLiteR115N494L2
