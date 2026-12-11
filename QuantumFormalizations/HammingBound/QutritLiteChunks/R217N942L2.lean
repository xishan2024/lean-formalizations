module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R217N940L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR217N942L2 : HammingKernelLiteWindow.rowBlock 217 942 2 = true := by
  decide +kernel

#print axioms checkedLiteR217N942L2
