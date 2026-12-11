module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R47N206L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR47N208L2 : HammingKernelLiteWindow.rowBlock 47 208 2 = true := by
  decide +kernel

#print axioms checkedLiteR47N208L2
