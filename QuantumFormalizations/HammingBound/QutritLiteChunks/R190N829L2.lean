module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R190N827L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR190N829L2 : HammingKernelLiteWindow.rowBlock 190 829 2 = true := by
  decide +kernel

#print axioms checkedLiteR190N829L2
