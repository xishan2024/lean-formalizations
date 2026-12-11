module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R149N662L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR150N636L2 : HammingKernelLiteWindow.rowBlock 150 636 2 = true := by
  decide +kernel

#print axioms checkedLiteR150N636L2
