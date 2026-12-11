module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R9N39L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR10N43L3 : HammingKernelLiteWindow.rowBlock 10 43 3 = true := by
  decide +kernel

#print axioms checkedLiteR10N43L3
