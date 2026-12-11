module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R191N829L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR191N831L2 : HammingKernelLiteWindow.rowBlock 191 831 2 = true := by
  decide +kernel

#print axioms checkedLiteR191N831L2
