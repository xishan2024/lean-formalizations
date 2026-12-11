module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R103N457L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR104N441L2 : HammingKernelLiteWindow.rowBlock 104 441 2 = true := by
  decide +kernel

#print axioms checkedLiteR104N441L2
