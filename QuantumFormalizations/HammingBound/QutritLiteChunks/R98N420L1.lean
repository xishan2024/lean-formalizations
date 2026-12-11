module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R98N419L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR98N420L1 : HammingKernelLiteWindow.rowBlock 98 420 1 = true := by
  decide +kernel

#print axioms checkedLiteR98N420L1
