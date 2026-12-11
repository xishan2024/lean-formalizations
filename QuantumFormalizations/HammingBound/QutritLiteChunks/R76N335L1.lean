module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R76N334L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR76N335L1 : HammingKernelLiteWindow.rowBlock 76 335 1 = true := by
  decide +kernel

#print axioms checkedLiteR76N335L1
