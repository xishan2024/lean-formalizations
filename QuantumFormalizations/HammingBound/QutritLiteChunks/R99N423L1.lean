module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R99N422L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR99N423L1 : HammingKernelLiteWindow.rowBlock 99 423 1 = true := by
  decide +kernel

#print axioms checkedLiteR99N423L1
