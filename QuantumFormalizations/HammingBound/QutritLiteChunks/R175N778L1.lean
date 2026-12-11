module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R175N776L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR175N778L1 : HammingKernelLiteWindow.rowBlock 175 778 1 = true := by
  decide +kernel

#print axioms checkedLiteR175N778L1
