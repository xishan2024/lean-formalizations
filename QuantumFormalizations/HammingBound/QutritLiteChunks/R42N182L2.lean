module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R42N180L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR42N182L2 : HammingKernelLiteWindow.rowBlock 42 182 2 = true := by
  decide +kernel

#print axioms checkedLiteR42N182L2
