module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R210N894L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR210N896L2 : HammingKernelLiteWindow.rowBlock 210 896 2 = true := by
  decide +kernel

#print axioms checkedLiteR210N896L2
