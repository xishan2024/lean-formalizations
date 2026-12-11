module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R176N772L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR176N774L2 : HammingKernelLiteWindow.rowBlock 176 774 2 = true := by
  decide +kernel

#print axioms checkedLiteR176N774L2
