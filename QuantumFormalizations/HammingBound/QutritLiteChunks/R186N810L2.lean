module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R186N808L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR186N810L2 : HammingKernelLiteWindow.rowBlock 186 810 2 = true := by
  decide +kernel

#print axioms checkedLiteR186N810L2
