module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R90N398L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR90N399L1 : HammingKernelLiteWindow.rowBlock 90 399 1 = true := by
  decide +kernel

#print axioms checkedLiteR90N399L1
