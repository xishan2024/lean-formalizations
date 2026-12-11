module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R193N834L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR193N836L2 : HammingKernelLiteWindow.rowBlock 193 836 2 = true := by
  decide +kernel

#print axioms checkedLiteR193N836L2
