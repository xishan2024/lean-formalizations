module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R154N653L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR154N655L2 : HammingKernelLiteWindow.rowBlock 154 655 2 = true := by
  decide +kernel

#print axioms checkedLiteR154N655L2
