module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R103N453L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR103N455L2 : HammingKernelLiteWindow.rowBlock 103 455 2 = true := by
  decide +kernel

#print axioms checkedLiteR103N455L2
