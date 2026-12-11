module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R213N939L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR213N941L2 : HammingKernelLiteWindow.rowBlock 213 941 2 = true := by
  decide +kernel

#print axioms checkedLiteR213N941L2
