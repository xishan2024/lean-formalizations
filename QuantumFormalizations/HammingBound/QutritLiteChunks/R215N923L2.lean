module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R215N921L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR215N923L2 : HammingKernelLiteWindow.rowBlock 215 923 2 = true := by
  decide +kernel

#print axioms checkedLiteR215N923L2
