module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R206N909L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR206N911L2 : HammingKernelLiteWindow.rowBlock 206 911 2 = true := by
  decide +kernel

#print axioms checkedLiteR206N911L2
