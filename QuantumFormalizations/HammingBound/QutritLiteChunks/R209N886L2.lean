module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R208N923L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR209N886L2 : HammingKernelLiteWindow.rowBlock 209 886 2 = true := by
  decide +kernel

#print axioms checkedLiteR209N886L2
