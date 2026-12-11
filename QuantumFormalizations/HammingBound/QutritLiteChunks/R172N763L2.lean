module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R172N761L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR172N763L2 : HammingKernelLiteWindow.rowBlock 172 763 2 = true := by
  decide +kernel

#print axioms checkedLiteR172N763L2
