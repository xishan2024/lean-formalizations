module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R196N843L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR196N845L2 : HammingKernelLiteWindow.rowBlock 196 845 2 = true := by
  decide +kernel

#print axioms checkedLiteR196N845L2
