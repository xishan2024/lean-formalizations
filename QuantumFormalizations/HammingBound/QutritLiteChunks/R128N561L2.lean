module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R128N559L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR128N561L2 : HammingKernelLiteWindow.rowBlock 128 561 2 = true := by
  decide +kernel

#print axioms checkedLiteR128N561L2
