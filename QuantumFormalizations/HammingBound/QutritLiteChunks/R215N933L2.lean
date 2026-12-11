module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R215N931L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR215N933L2 : HammingKernelLiteWindow.rowBlock 215 933 2 = true := by
  decide +kernel

#print axioms checkedLiteR215N933L2
