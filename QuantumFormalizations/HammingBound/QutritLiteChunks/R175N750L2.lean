module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R175N748L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR175N750L2 : HammingKernelLiteWindow.rowBlock 175 750 2 = true := by
  decide +kernel

#print axioms checkedLiteR175N750L2
