module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R191N847L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR191N849L1 : HammingKernelLiteWindow.rowBlock 191 849 1 = true := by
  decide +kernel

#print axioms checkedLiteR191N849L1
