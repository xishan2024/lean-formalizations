module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R47N202L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR47N204L2 : HammingKernelLiteWindow.rowBlock 47 204 2 = true := by
  decide +kernel

#print axioms checkedLiteR47N204L2
