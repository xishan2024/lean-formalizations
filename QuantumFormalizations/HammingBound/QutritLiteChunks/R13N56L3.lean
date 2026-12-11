module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R12N51L4
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR13N56L3 : HammingKernelLiteWindow.rowBlock 13 56 3 = true := by
  decide +kernel

#print axioms checkedLiteR13N56L3
