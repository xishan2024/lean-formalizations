module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R210N896L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR210N898L2 : HammingKernelLiteWindow.rowBlock 210 898 2 = true := by
  decide +kernel

#print axioms checkedLiteR210N898L2
