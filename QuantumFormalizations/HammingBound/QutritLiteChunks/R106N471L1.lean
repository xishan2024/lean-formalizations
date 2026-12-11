module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R106N469L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR106N471L1 : HammingKernelLiteWindow.rowBlock 106 471 1 = true := by
  decide +kernel

#print axioms checkedLiteR106N471L1
