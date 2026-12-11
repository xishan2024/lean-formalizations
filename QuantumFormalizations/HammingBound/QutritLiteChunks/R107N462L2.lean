module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R107N460L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR107N462L2 : HammingKernelLiteWindow.rowBlock 107 462 2 = true := by
  decide +kernel

#print axioms checkedLiteR107N462L2
