module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R84N357L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR84N358L1 : HammingKernelLiteWindow.rowBlock 84 358 1 = true := by
  decide +kernel

#print axioms checkedLiteR84N358L1
