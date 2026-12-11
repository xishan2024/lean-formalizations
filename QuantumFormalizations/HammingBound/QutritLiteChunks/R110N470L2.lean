module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R110N468L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR110N470L2 : HammingKernelLiteWindow.rowBlock 110 470 2 = true := by
  decide +kernel

#print axioms checkedLiteR110N470L2
