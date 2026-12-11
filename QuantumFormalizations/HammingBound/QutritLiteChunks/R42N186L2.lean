module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R42N184L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR42N186L2 : HammingKernelLiteWindow.rowBlock 42 186 2 = true := by
  decide +kernel

#print axioms checkedLiteR42N186L2
