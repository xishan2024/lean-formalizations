module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R171N753L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR171N755L2 : HammingKernelLiteWindow.rowBlock 171 755 2 = true := by
  decide +kernel

#print axioms checkedLiteR171N755L2
