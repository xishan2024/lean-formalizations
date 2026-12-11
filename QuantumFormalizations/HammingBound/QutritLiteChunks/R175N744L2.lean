module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R175N742L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR175N744L2 : HammingKernelLiteWindow.rowBlock 175 744 2 = true := by
  decide +kernel

#print axioms checkedLiteR175N744L2
