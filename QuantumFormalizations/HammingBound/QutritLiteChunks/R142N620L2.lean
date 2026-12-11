module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R142N618L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR142N620L2 : HammingKernelLiteWindow.rowBlock 142 620 2 = true := by
  decide +kernel

#print axioms checkedLiteR142N620L2
