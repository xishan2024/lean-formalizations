module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R68N300L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR68N301L1 : HammingKernelLiteWindow.rowBlock 68 301 1 = true := by
  decide +kernel

#print axioms checkedLiteR68N301L1
