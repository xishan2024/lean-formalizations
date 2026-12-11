module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R215N955L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR216N915L2 : HammingKernelLiteWindow.rowBlock 216 915 2 = true := by
  decide +kernel

#print axioms checkedLiteR216N915L2
