module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R176N780L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR176N782L1 : HammingKernelLiteWindow.rowBlock 176 782 1 = true := by
  decide +kernel

#print axioms checkedLiteR176N782L1
