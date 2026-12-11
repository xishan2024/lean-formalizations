module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R83N364L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR83N365L1 : HammingKernelLiteWindow.rowBlock 83 365 1 = true := by
  decide +kernel

#print axioms checkedLiteR83N365L1
