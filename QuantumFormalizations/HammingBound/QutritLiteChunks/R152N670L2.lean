module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R152N668L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR152N670L2 : HammingKernelLiteWindow.rowBlock 152 670 2 = true := by
  decide +kernel

#print axioms checkedLiteR152N670L2
