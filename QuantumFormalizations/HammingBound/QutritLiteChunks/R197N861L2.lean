module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R197N859L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR197N861L2 : HammingKernelLiteWindow.rowBlock 197 861 2 = true := by
  decide +kernel

#print axioms checkedLiteR197N861L2
