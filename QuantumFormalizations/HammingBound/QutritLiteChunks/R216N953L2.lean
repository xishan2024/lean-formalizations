module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R216N951L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR216N953L2 : HammingKernelLiteWindow.rowBlock 216 953 2 = true := by
  decide +kernel

#print axioms checkedLiteR216N953L2
