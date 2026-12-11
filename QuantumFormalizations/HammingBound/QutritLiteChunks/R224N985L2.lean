module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N983L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR224N985L2 : HammingKernelLiteWindow.rowBlock 224 985 2 = true := by
  decide +kernel

#print axioms checkedLiteR224N985L2
