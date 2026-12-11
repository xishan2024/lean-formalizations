module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R124N540L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR124N542L2 : HammingKernelLiteWindow.rowBlock 124 542 2 = true := by
  decide +kernel

#print axioms checkedLiteR124N542L2
