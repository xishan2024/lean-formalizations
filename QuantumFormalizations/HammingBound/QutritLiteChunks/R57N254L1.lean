module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R57N252L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR57N254L1 : HammingKernelLiteWindow.rowBlock 57 254 1 = true := by
  decide +kernel

#print axioms checkedLiteR57N254L1
