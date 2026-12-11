module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R98N436L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR99N420L1 : HammingKernelLiteWindow.rowBlock 99 420 1 = true := by
  decide +kernel

#print axioms checkedLiteR99N420L1
