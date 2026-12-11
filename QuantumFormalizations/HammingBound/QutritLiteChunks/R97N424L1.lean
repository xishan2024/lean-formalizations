module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R97N423L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR97N424L1 : HammingKernelLiteWindow.rowBlock 97 424 1 = true := by
  decide +kernel

#print axioms checkedLiteR97N424L1
