module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R60N257L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR60N259L2 : HammingKernelLiteWindow.rowBlock 60 259 2 = true := by
  decide +kernel

#print axioms checkedLiteR60N259L2
