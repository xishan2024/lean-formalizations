module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R129N571L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR129N573L1 : HammingKernelLiteWindow.rowBlock 129 573 1 = true := by
  decide +kernel

#print axioms checkedLiteR129N573L1
