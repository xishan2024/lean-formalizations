module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R71N304L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR71N305L1 : HammingKernelLiteWindow.rowBlock 71 305 1 = true := by
  decide +kernel

#print axioms checkedLiteR71N305L1
