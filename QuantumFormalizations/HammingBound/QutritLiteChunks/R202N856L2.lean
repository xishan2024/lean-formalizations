module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R201N892L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR202N856L2 : HammingKernelLiteWindow.rowBlock 202 856 2 = true := by
  decide +kernel

#print axioms checkedLiteR202N856L2
