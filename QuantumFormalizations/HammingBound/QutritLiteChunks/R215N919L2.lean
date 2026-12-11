module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R215N917L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR215N919L2 : HammingKernelLiteWindow.rowBlock 215 919 2 = true := by
  decide +kernel

#print axioms checkedLiteR215N919L2
