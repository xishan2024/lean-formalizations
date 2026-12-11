module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R214N927L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR214N929L2 : HammingKernelLiteWindow.rowBlock 214 929 2 = true := by
  decide +kernel

#print axioms checkedLiteR214N929L2
