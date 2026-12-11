module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R109N482L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR109N484L2 : HammingKernelLiteWindow.rowBlock 109 484 2 = true := by
  decide +kernel

#print axioms checkedLiteR109N484L2
