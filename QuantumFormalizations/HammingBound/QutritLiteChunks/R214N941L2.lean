module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R214N939L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR214N941L2 : HammingKernelLiteWindow.rowBlock 214 941 2 = true := by
  decide +kernel

#print axioms checkedLiteR214N941L2
