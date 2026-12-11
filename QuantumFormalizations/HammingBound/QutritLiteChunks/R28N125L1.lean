module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R28N123L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR28N125L1 : HammingKernelLiteWindow.rowBlock 28 125 1 = true := by
  decide +kernel

#print axioms checkedLiteR28N125L1
