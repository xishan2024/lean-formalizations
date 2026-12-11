module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R60N267L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR61N259L2 : HammingKernelLiteWindow.rowBlock 61 259 2 = true := by
  decide +kernel

#print axioms checkedLiteR61N259L2
