module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R115N488L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR115N490L2 : HammingKernelLiteWindow.rowBlock 115 490 2 = true := by
  decide +kernel

#print axioms checkedLiteR115N490L2
