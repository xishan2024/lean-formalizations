module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R200N848L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR200N850L2 : HammingKernelLiteWindow.rowBlock 200 850 2 = true := by
  decide +kernel

#print axioms checkedLiteR200N850L2
