module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R69N301L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR69N302L1 : HammingKernelLiteWindow.rowBlock 69 302 1 = true := by
  decide +kernel

#print axioms checkedLiteR69N302L1
