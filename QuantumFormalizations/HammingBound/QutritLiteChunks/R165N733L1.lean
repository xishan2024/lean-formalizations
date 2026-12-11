module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R165N731L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR165N733L1 : HammingKernelLiteWindow.rowBlock 165 733 1 = true := by
  decide +kernel

#print axioms checkedLiteR165N733L1
