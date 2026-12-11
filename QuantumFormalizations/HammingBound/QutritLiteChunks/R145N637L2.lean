module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R145N635L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR145N637L2 : HammingKernelLiteWindow.rowBlock 145 637 2 = true := by
  decide +kernel

#print axioms checkedLiteR145N637L2
