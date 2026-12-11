module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R117N518L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR117N520L1 : HammingKernelLiteWindow.rowBlock 117 520 1 = true := by
  decide +kernel

#print axioms checkedLiteR117N520L1
