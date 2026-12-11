module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R166N704L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR166N706L2 : HammingKernelLiteWindow.rowBlock 166 706 2 = true := by
  decide +kernel

#print axioms checkedLiteR166N706L2
