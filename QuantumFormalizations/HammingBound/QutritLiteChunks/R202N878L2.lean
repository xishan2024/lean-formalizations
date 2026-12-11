module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R202N876L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR202N878L2 : HammingKernelLiteWindow.rowBlock 202 878 2 = true := by
  decide +kernel

#print axioms checkedLiteR202N878L2
