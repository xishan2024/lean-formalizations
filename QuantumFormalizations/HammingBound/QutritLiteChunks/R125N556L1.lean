module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R125N554L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR125N556L1 : HammingKernelLiteWindow.rowBlock 125 556 1 = true := by
  decide +kernel

#print axioms checkedLiteR125N556L1
