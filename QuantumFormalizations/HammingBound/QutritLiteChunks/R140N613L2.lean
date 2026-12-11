module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R140N611L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR140N613L2 : HammingKernelLiteWindow.rowBlock 140 613 2 = true := by
  decide +kernel

#print axioms checkedLiteR140N613L2
