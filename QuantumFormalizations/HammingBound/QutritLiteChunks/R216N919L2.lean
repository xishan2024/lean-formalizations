module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R216N917L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR216N919L2 : HammingKernelLiteWindow.rowBlock 216 919 2 = true := by
  decide +kernel

#print axioms checkedLiteR216N919L2
