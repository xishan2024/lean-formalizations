module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R217N958L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR217N960L2 : HammingKernelLiteWindow.rowBlock 217 960 2 = true := by
  decide +kernel

#print axioms checkedLiteR217N960L2
