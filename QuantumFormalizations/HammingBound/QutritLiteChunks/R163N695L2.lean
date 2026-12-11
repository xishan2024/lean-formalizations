module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R163N693L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR163N695L2 : HammingKernelLiteWindow.rowBlock 163 695 2 = true := by
  decide +kernel

#print axioms checkedLiteR163N695L2
