module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R212N942L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR213N903L2 : HammingKernelLiteWindow.rowBlock 213 903 2 = true := by
  decide +kernel

#print axioms checkedLiteR213N903L2
