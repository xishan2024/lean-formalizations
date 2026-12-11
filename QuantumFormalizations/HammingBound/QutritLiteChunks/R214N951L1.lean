module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R214N949L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR214N951L1 : HammingKernelLiteWindow.rowBlock 214 951 1 = true := by
  decide +kernel

#print axioms checkedLiteR214N951L1
