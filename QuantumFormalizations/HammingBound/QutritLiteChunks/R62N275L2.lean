module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R62N273L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR62N275L2 : HammingKernelLiteWindow.rowBlock 62 275 2 = true := by
  decide +kernel

#print axioms checkedLiteR62N275L2
