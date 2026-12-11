module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R52N221L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR52N223L2 : HammingKernelLiteWindow.rowBlock 52 223 2 = true := by
  decide +kernel

#print axioms checkedLiteR52N223L2
