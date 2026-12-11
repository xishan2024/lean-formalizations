module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R171N759L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR172N729L2 : HammingKernelLiteWindow.rowBlock 172 729 2 = true := by
  decide +kernel

#print axioms checkedLiteR172N729L2
