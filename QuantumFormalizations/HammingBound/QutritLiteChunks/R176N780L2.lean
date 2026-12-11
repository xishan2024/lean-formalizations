module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R176N778L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR176N780L2 : HammingKernelLiteWindow.rowBlock 176 780 2 = true := by
  decide +kernel

#print axioms checkedLiteR176N780L2
