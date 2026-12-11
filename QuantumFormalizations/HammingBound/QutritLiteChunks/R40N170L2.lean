module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R39N174L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR40N170L2 : HammingKernelLiteWindow.rowBlock 40 170 2 = true := by
  decide +kernel

#print axioms checkedLiteR40N170L2
