module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R70N311L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR71N301L1 : HammingKernelLiteWindow.rowBlock 71 301 1 = true := by
  decide +kernel

#print axioms checkedLiteR71N301L1
