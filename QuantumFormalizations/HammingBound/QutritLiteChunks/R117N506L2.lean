module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R117N504L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR117N506L2 : HammingKernelLiteWindow.rowBlock 117 506 2 = true := by
  decide +kernel

#print axioms checkedLiteR117N506L2
