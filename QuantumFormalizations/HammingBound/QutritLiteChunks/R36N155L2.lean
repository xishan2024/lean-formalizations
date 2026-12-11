module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R36N153L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR36N155L2 : HammingKernelLiteWindow.rowBlock 36 155 2 = true := by
  decide +kernel

#print axioms checkedLiteR36N155L2
