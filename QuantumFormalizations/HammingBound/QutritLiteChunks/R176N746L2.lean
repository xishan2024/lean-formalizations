module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R175N778L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR176N746L2 : HammingKernelLiteWindow.rowBlock 176 746 2 = true := by
  decide +kernel

#print axioms checkedLiteR176N746L2
