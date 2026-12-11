module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R108N478L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR108N480L1 : HammingKernelLiteWindow.rowBlock 108 480 1 = true := by
  decide +kernel

#print axioms checkedLiteR108N480L1
