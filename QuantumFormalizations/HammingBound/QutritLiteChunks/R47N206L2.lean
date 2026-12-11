module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R47N204L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR47N206L2 : HammingKernelLiteWindow.rowBlock 47 206 2 = true := by
  decide +kernel

#print axioms checkedLiteR47N206L2
