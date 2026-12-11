module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R106N471L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR107N454L2 : HammingKernelLiteWindow.rowBlock 107 454 2 = true := by
  decide +kernel

#print axioms checkedLiteR107N454L2
