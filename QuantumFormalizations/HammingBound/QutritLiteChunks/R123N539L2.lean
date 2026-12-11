module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R123N537L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR123N539L2 : HammingKernelLiteWindow.rowBlock 123 539 2 = true := by
  decide +kernel

#print axioms checkedLiteR123N539L2
