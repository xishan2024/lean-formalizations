module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R222N985L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR223N945L2 : HammingKernelLiteWindow.rowBlock 223 945 2 = true := by
  decide +kernel

#print axioms checkedLiteR223N945L2
