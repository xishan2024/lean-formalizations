module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R41N176L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR41N178L2 : HammingKernelLiteWindow.rowBlock 41 178 2 = true := by
  decide +kernel

#print axioms checkedLiteR41N178L2
