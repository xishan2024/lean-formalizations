module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R10N43L3
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR11N47L3 : HammingKernelLiteWindow.rowBlock 11 47 3 = true := by
  decide +kernel

#print axioms checkedLiteR11N47L3
