module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R120N531L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR120N533L1 : HammingKernelLiteWindow.rowBlock 120 533 1 = true := by
  decide +kernel

#print axioms checkedLiteR120N533L1
