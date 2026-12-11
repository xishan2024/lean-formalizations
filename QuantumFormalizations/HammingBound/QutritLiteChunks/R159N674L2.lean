module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R158N702L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR159N674L2 : HammingKernelLiteWindow.rowBlock 159 674 2 = true := by
  decide +kernel

#print axioms checkedLiteR159N674L2
