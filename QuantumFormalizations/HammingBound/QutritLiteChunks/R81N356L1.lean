module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R81N355L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR81N356L1 : HammingKernelLiteWindow.rowBlock 81 356 1 = true := by
  decide +kernel

#print axioms checkedLiteR81N356L1
