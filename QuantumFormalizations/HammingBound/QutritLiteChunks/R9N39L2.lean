module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R8N34L3
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR9N39L2 : HammingKernelLiteWindow.rowBlock 9 39 2 = true := by
  decide +kernel

#print axioms checkedLiteR9N39L2
