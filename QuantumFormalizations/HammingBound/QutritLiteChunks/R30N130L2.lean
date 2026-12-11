module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R30N128L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR30N130L2 : HammingKernelLiteWindow.rowBlock 30 130 2 = true := by
  decide +kernel

#print axioms checkedLiteR30N130L2
