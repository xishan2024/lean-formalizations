module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R128N569L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR129N547L2 : HammingKernelLiteWindow.rowBlock 129 547 2 = true := by
  decide +kernel

#print axioms checkedLiteR129N547L2
