module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R116N494L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR116N496L2 : HammingKernelLiteWindow.rowBlock 116 496 2 = true := by
  decide +kernel

#print axioms checkedLiteR116N496L2
