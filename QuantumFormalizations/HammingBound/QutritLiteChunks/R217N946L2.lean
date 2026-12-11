module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R217N944L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR217N946L2 : HammingKernelLiteWindow.rowBlock 217 946 2 = true := by
  decide +kernel

#print axioms checkedLiteR217N946L2
