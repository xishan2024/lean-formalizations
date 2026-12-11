module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R53N235L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR54N229L2 : HammingKernelLiteWindow.rowBlock 54 229 2 = true := by
  decide +kernel

#print axioms checkedLiteR54N229L2
