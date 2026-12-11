module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R46N203L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR46N205L1 : HammingKernelLiteWindow.rowBlock 46 205 1 = true := by
  decide +kernel

#print axioms checkedLiteR46N205L1
