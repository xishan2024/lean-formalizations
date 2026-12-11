module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R66N290L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR66N292L2 : HammingKernelLiteWindow.rowBlock 66 292 2 = true := by
  decide +kernel

#print axioms checkedLiteR66N292L2
