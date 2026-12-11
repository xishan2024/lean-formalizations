module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R180N783L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR180N785L2 : HammingKernelLiteWindow.rowBlock 180 785 2 = true := by
  decide +kernel

#print axioms checkedLiteR180N785L2
