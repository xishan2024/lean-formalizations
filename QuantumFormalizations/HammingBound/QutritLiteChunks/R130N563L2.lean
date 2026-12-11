module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R130N561L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR130N563L2 : HammingKernelLiteWindow.rowBlock 130 563 2 = true := by
  decide +kernel

#print axioms checkedLiteR130N563L2
