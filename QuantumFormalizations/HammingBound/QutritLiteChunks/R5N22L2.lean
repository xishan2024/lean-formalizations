module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R4N17L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR5N22L2 : HammingKernelLiteWindow.rowBlock 5 22 2 = true := by
  decide +kernel

#print axioms checkedLiteR5N22L2
