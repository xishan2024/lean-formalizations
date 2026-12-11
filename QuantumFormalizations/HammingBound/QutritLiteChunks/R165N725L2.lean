module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R165N723L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR165N725L2 : HammingKernelLiteWindow.rowBlock 165 725 2 = true := by
  decide +kernel

#print axioms checkedLiteR165N725L2
