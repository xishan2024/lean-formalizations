module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R134N596L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR135N572L2 : HammingKernelLiteWindow.rowBlock 135 572 2 = true := by
  decide +kernel

#print axioms checkedLiteR135N572L2
