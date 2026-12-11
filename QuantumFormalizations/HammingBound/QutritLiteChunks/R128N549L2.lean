module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R128N547L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR128N549L2 : HammingKernelLiteWindow.rowBlock 128 549 2 = true := by
  decide +kernel

#print axioms checkedLiteR128N549L2
