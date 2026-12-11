module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R43N185L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR43N187L2 : HammingKernelLiteWindow.rowBlock 43 187 2 = true := by
  decide +kernel

#print axioms checkedLiteR43N187L2
