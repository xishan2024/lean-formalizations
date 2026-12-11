module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R192N840L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR192N842L2 : HammingKernelLiteWindow.rowBlock 192 842 2 = true := by
  decide +kernel

#print axioms checkedLiteR192N842L2
