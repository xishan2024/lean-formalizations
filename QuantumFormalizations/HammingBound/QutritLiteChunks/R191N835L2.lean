module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R191N833L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR191N835L2 : HammingKernelLiteWindow.rowBlock 191 835 2 = true := by
  decide +kernel

#print axioms checkedLiteR191N835L2
