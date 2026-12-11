module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R125N530L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR125N532L2 : HammingKernelLiteWindow.rowBlock 125 532 2 = true := by
  decide +kernel

#print axioms checkedLiteR125N532L2
