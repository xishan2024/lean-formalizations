module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R222N967L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR222N969L2 : HammingKernelLiteWindow.rowBlock 222 969 2 = true := by
  decide +kernel

#print axioms checkedLiteR222N969L2
