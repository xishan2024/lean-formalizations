module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R197N873L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR197N875L1 : HammingKernelLiteWindow.rowBlock 197 875 1 = true := by
  decide +kernel

#print axioms checkedLiteR197N875L1
