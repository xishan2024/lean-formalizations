module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R165N733L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR166N704L2 : HammingKernelLiteWindow.rowBlock 166 704 2 = true := by
  decide +kernel

#print axioms checkedLiteR166N704L2
