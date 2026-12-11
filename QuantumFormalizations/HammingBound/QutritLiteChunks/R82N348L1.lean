module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R81N360L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR82N348L1 : HammingKernelLiteWindow.rowBlock 82 348 1 = true := by
  decide +kernel

#print axioms checkedLiteR82N348L1
