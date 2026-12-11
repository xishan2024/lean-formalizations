module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R170N755L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR171N725L2 : HammingKernelLiteWindow.rowBlock 171 725 2 = true := by
  decide +kernel

#print axioms checkedLiteR171N725L2
