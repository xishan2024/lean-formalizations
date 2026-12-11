module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R128N549L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR128N551L2 : HammingKernelLiteWindow.rowBlock 128 551 2 = true := by
  decide +kernel

#print axioms checkedLiteR128N551L2
