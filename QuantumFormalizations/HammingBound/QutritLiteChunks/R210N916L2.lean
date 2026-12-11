module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R210N914L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR210N916L2 : HammingKernelLiteWindow.rowBlock 210 916 2 = true := by
  decide +kernel

#print axioms checkedLiteR210N916L2
