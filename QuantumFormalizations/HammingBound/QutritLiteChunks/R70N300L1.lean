module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R70N299L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR70N300L1 : HammingKernelLiteWindow.rowBlock 70 300 1 = true := by
  decide +kernel

#print axioms checkedLiteR70N300L1
