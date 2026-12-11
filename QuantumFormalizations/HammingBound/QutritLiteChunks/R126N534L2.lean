module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R125N556L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR126N534L2 : HammingKernelLiteWindow.rowBlock 126 534 2 = true := by
  decide +kernel

#print axioms checkedLiteR126N534L2
