module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R85N378L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR86N365L1 : HammingKernelLiteWindow.rowBlock 86 365 1 = true := by
  decide +kernel

#print axioms checkedLiteR86N365L1
