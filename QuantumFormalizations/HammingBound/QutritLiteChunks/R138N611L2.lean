module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R138N609L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR138N611L2 : HammingKernelLiteWindow.rowBlock 138 611 2 = true := by
  decide +kernel

#print axioms checkedLiteR138N611L2
