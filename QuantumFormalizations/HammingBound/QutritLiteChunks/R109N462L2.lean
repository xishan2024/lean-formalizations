module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R108N480L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR109N462L2 : HammingKernelLiteWindow.rowBlock 109 462 2 = true := by
  decide +kernel

#print axioms checkedLiteR109N462L2
