module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R118N510L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR118N512L2 : HammingKernelLiteWindow.rowBlock 118 512 2 = true := by
  decide +kernel

#print axioms checkedLiteR118N512L2
