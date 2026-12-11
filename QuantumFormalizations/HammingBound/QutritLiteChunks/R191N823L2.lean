module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R191N821L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR191N823L2 : HammingKernelLiteWindow.rowBlock 191 823 2 = true := by
  decide +kernel

#print axioms checkedLiteR191N823L2
