module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R95N415L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR95N416L1 : HammingKernelLiteWindow.rowBlock 95 416 1 = true := by
  decide +kernel

#print axioms checkedLiteR95N416L1
