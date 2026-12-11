module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R143N630L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR143N632L2 : HammingKernelLiteWindow.rowBlock 143 632 2 = true := by
  decide +kernel

#print axioms checkedLiteR143N632L2
