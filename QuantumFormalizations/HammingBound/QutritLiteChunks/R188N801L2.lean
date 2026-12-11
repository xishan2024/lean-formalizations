module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R188N799L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR188N801L2 : HammingKernelLiteWindow.rowBlock 188 801 2 = true := by
  decide +kernel

#print axioms checkedLiteR188N801L2
