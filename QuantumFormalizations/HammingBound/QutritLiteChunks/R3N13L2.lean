module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R2N9L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR3N13L2 : HammingKernelLiteWindow.rowBlock 3 13 2 = true := by
  decide +kernel

#print axioms checkedLiteR3N13L2
