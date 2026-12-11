module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R51N227L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR52N221L2 : HammingKernelLiteWindow.rowBlock 52 221 2 = true := by
  decide +kernel

#print axioms checkedLiteR52N221L2
