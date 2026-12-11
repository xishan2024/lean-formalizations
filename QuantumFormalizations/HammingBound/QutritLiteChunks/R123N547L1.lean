module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R123N545L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR123N547L1 : HammingKernelLiteWindow.rowBlock 123 547 1 = true := by
  decide +kernel

#print axioms checkedLiteR123N547L1
