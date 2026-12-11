module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R172N745L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR172N747L2 : HammingKernelLiteWindow.rowBlock 172 747 2 = true := by
  decide +kernel

#print axioms checkedLiteR172N747L2
