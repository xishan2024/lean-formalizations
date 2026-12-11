module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R26N115L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR27N115L2 : HammingKernelLiteWindow.rowBlock 27 115 2 = true := by
  decide +kernel

#print axioms checkedLiteR27N115L2
