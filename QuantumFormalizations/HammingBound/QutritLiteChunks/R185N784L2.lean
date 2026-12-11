module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R184N818L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR185N784L2 : HammingKernelLiteWindow.rowBlock 185 784 2 = true := by
  decide +kernel

#print axioms checkedLiteR185N784L2
