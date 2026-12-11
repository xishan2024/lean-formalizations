module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R55N245L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR56N238L2 : HammingKernelLiteWindow.rowBlock 56 238 2 = true := by
  decide +kernel

#print axioms checkedLiteR56N238L2
