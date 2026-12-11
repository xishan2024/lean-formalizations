module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R221N975L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR221N977L2 : HammingKernelLiteWindow.rowBlock 221 977 2 = true := by
  decide +kernel

#print axioms checkedLiteR221N977L2
