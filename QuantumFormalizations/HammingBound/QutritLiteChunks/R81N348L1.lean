module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R81N347L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR81N348L1 : HammingKernelLiteWindow.rowBlock 81 348 1 = true := by
  decide +kernel

#print axioms checkedLiteR81N348L1
