module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R173N745L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR173N747L2 : HammingKernelLiteWindow.rowBlock 173 747 2 = true := by
  decide +kernel

#print axioms checkedLiteR173N747L2
