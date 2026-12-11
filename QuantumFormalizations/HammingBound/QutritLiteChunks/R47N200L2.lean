module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R46N205L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR47N200L2 : HammingKernelLiteWindow.rowBlock 47 200 2 = true := by
  decide +kernel

#print axioms checkedLiteR47N200L2
