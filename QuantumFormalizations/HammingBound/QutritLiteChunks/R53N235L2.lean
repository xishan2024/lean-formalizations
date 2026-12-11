module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R53N233L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR53N235L2 : HammingKernelLiteWindow.rowBlock 53 235 2 = true := by
  decide +kernel

#print axioms checkedLiteR53N235L2
