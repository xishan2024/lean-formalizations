module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R56N246L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR56N248L2 : HammingKernelLiteWindow.rowBlock 56 248 2 = true := by
  decide +kernel

#print axioms checkedLiteR56N248L2
