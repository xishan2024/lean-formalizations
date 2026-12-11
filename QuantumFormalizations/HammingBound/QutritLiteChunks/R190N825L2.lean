module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R190N823L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR190N825L2 : HammingKernelLiteWindow.rowBlock 190 825 2 = true := by
  decide +kernel

#print axioms checkedLiteR190N825L2
