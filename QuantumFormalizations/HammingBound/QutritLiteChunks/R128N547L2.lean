module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R128N545L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR128N547L2 : HammingKernelLiteWindow.rowBlock 128 547 2 = true := by
  decide +kernel

#print axioms checkedLiteR128N547L2
