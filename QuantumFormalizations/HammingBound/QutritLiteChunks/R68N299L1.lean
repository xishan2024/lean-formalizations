module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R68N298L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR68N299L1 : HammingKernelLiteWindow.rowBlock 68 299 1 = true := by
  decide +kernel

#print axioms checkedLiteR68N299L1
