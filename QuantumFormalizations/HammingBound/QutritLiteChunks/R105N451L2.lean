module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R105N449L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR105N451L2 : HammingKernelLiteWindow.rowBlock 105 451 2 = true := by
  decide +kernel

#print axioms checkedLiteR105N451L2
