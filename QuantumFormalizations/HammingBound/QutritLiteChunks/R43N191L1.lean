module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R43N189L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR43N191L1 : HammingKernelLiteWindow.rowBlock 43 191 1 = true := by
  decide +kernel

#print axioms checkedLiteR43N191L1
