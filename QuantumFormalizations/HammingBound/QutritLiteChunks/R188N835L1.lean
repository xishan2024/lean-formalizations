module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R188N833L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR188N835L1 : HammingKernelLiteWindow.rowBlock 188 835 1 = true := by
  decide +kernel

#print axioms checkedLiteR188N835L1
