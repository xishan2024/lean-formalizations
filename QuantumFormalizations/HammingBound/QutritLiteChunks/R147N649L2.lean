module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R147N647L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR147N649L2 : HammingKernelLiteWindow.rowBlock 147 649 2 = true := by
  decide +kernel

#print axioms checkedLiteR147N649L2
