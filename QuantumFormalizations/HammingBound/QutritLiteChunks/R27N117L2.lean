module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R27N115L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR27N117L2 : HammingKernelLiteWindow.rowBlock 27 117 2 = true := by
  decide +kernel

#print axioms checkedLiteR27N117L2
