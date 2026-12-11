module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R92N402L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR92N403L1 : HammingKernelLiteWindow.rowBlock 92 403 1 = true := by
  decide +kernel

#print axioms checkedLiteR92N403L1
