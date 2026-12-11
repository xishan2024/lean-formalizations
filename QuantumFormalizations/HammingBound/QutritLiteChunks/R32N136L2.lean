module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R31N138L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR32N136L2 : HammingKernelLiteWindow.rowBlock 32 136 2 = true := by
  decide +kernel

#print axioms checkedLiteR32N136L2
