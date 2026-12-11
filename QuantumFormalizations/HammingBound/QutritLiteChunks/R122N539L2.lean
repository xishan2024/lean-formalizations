module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R122N537L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR122N539L2 : HammingKernelLiteWindow.rowBlock 122 539 2 = true := by
  decide +kernel

#print axioms checkedLiteR122N539L2
