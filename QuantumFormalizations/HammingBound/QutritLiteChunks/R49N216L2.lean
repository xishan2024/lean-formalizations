module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R49N214L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR49N216L2 : HammingKernelLiteWindow.rowBlock 49 216 2 = true := by
  decide +kernel

#print axioms checkedLiteR49N216L2
