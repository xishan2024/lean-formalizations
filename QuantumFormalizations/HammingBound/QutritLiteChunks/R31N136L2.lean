module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R31N134L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR31N136L2 : HammingKernelLiteWindow.rowBlock 31 136 2 = true := by
  decide +kernel

#print axioms checkedLiteR31N136L2
