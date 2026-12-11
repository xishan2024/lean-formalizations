module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R140N621L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR141N598L2 : HammingKernelLiteWindow.rowBlock 141 598 2 = true := by
  decide +kernel

#print axioms checkedLiteR141N598L2
