module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R53N231L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR53N233L2 : HammingKernelLiteWindow.rowBlock 53 233 2 = true := by
  decide +kernel

#print axioms checkedLiteR53N233L2
