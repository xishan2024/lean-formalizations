module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R66N288L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR66N290L2 : HammingKernelLiteWindow.rowBlock 66 290 2 = true := by
  decide +kernel

#print axioms checkedLiteR66N290L2
