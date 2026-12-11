module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R22N94L5
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR23N98L6 : HammingKernelLiteWindow.rowBlock 23 98 6 = true := by
  decide +kernel

#print axioms checkedLiteR23N98L6
