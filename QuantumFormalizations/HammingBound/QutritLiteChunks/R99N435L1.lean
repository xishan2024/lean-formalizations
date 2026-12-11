module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R99N434L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR99N435L1 : HammingKernelLiteWindow.rowBlock 99 435 1 = true := by
  decide +kernel

#print axioms checkedLiteR99N435L1
