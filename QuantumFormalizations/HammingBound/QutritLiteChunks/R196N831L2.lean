module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R195N866L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR196N831L2 : HammingKernelLiteWindow.rowBlock 196 831 2 = true := by
  decide +kernel

#print axioms checkedLiteR196N831L2
