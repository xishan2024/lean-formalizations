module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R74N326L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR74N327L1 : HammingKernelLiteWindow.rowBlock 74 327 1 = true := by
  decide +kernel

#print axioms checkedLiteR74N327L1
