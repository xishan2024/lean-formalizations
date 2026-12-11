module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R172N747L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR172N749L2 : HammingKernelLiteWindow.rowBlock 172 749 2 = true := by
  decide +kernel

#print axioms checkedLiteR172N749L2
