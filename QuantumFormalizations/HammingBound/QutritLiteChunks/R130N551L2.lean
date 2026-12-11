module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R129N573L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR130N551L2 : HammingKernelLiteWindow.rowBlock 130 551 2 = true := by
  decide +kernel

#print axioms checkedLiteR130N551L2
