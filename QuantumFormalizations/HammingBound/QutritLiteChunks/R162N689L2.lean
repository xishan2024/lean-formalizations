module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R162N687L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR162N689L2 : HammingKernelLiteWindow.rowBlock 162 689 2 = true := by
  decide +kernel

#print axioms checkedLiteR162N689L2
