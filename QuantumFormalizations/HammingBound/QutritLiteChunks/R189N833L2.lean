module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R189N831L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR189N833L2 : HammingKernelLiteWindow.rowBlock 189 833 2 = true := by
  decide +kernel

#print axioms checkedLiteR189N833L2
