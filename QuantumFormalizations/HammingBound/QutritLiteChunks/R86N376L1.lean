module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R86N375L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR86N376L1 : HammingKernelLiteWindow.rowBlock 86 376 1 = true := by
  decide +kernel

#print axioms checkedLiteR86N376L1
