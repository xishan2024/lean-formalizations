module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R191N823L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR191N825L2 : HammingKernelLiteWindow.rowBlock 191 825 2 = true := by
  decide +kernel

#print axioms checkedLiteR191N825L2
