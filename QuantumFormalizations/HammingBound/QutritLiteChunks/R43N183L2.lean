module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R42N186L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR43N183L2 : HammingKernelLiteWindow.rowBlock 43 183 2 = true := by
  decide +kernel

#print axioms checkedLiteR43N183L2
