module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R134N574L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR134N576L2 : HammingKernelLiteWindow.rowBlock 134 576 2 = true := by
  decide +kernel

#print axioms checkedLiteR134N576L2
