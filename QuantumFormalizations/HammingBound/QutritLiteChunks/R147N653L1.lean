module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R147N651L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR147N653L1 : HammingKernelLiteWindow.rowBlock 147 653 1 = true := by
  decide +kernel

#print axioms checkedLiteR147N653L1
