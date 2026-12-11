module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R94N416L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR94N417L1 : HammingKernelLiteWindow.rowBlock 94 417 1 = true := by
  decide +kernel

#print axioms checkedLiteR94N417L1
