module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R174N773L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR175N742L2 : HammingKernelLiteWindow.rowBlock 175 742 2 = true := by
  decide +kernel

#print axioms checkedLiteR175N742L2
