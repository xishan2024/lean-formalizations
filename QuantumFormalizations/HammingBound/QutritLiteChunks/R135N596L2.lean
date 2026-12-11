module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R135N594L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR135N596L2 : HammingKernelLiteWindow.rowBlock 135 596 2 = true := by
  decide +kernel

#print axioms checkedLiteR135N596L2
