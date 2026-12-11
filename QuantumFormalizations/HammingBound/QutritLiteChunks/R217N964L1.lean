module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R217N962L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR217N964L1 : HammingKernelLiteWindow.rowBlock 217 964 1 = true := by
  decide +kernel

#print axioms checkedLiteR217N964L1
