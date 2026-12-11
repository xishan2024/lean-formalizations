module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R62N275L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR63N267L2 : HammingKernelLiteWindow.rowBlock 63 267 2 = true := by
  decide +kernel

#print axioms checkedLiteR63N267L2
