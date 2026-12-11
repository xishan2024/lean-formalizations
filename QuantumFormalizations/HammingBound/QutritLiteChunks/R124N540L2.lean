module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R124N538L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR124N540L2 : HammingKernelLiteWindow.rowBlock 124 540 2 = true := by
  decide +kernel

#print axioms checkedLiteR124N540L2
