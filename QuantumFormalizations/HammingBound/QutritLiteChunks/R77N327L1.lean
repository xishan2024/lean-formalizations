module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R76N338L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR77N327L1 : HammingKernelLiteWindow.rowBlock 77 327 1 = true := by
  decide +kernel

#print axioms checkedLiteR77N327L1
