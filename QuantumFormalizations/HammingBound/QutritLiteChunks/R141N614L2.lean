module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R141N612L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR141N614L2 : HammingKernelLiteWindow.rowBlock 141 614 2 = true := by
  decide +kernel

#print axioms checkedLiteR141N614L2
