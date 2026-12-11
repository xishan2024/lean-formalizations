module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R64N278L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR64N280L2 : HammingKernelLiteWindow.rowBlock 64 280 2 = true := by
  decide +kernel

#print axioms checkedLiteR64N280L2
