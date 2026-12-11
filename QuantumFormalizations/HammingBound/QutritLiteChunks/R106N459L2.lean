module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R106N457L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR106N459L2 : HammingKernelLiteWindow.rowBlock 106 459 2 = true := by
  decide +kernel

#print axioms checkedLiteR106N459L2
