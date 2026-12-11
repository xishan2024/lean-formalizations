module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R43N191L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR44N187L2 : HammingKernelLiteWindow.rowBlock 44 187 2 = true := by
  decide +kernel

#print axioms checkedLiteR44N187L2
