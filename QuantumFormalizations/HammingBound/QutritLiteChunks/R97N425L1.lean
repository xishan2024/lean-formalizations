module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R97N424L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR97N425L1 : HammingKernelLiteWindow.rowBlock 97 425 1 = true := by
  decide +kernel

#print axioms checkedLiteR97N425L1
