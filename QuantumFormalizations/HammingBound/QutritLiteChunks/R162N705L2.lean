module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R162N703L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR162N705L2 : HammingKernelLiteWindow.rowBlock 162 705 2 = true := by
  decide +kernel

#print axioms checkedLiteR162N705L2
