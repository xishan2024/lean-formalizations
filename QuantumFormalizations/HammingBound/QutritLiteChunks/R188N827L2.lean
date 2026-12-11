module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R188N825L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR188N827L2 : HammingKernelLiteWindow.rowBlock 188 827 2 = true := by
  decide +kernel

#print axioms checkedLiteR188N827L2
