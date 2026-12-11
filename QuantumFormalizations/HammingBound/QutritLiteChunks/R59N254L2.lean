module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R59N252L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR59N254L2 : HammingKernelLiteWindow.rowBlock 59 254 2 = true := by
  decide +kernel

#print axioms checkedLiteR59N254L2
