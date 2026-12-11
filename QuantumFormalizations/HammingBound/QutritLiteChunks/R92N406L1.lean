module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R92N405L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR92N406L1 : HammingKernelLiteWindow.rowBlock 92 406 1 = true := by
  decide +kernel

#print axioms checkedLiteR92N406L1
