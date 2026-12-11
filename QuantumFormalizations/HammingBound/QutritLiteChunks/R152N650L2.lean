module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R152N648L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR152N650L2 : HammingKernelLiteWindow.rowBlock 152 650 2 = true := by
  decide +kernel

#print axioms checkedLiteR152N650L2
