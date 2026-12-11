module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R84N373L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR85N361L1 : HammingKernelLiteWindow.rowBlock 85 361 1 = true := by
  decide +kernel

#print axioms checkedLiteR85N361L1
