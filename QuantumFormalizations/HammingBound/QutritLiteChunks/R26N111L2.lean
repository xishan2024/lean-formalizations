module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R25N106L7
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR26N111L2 : HammingKernelLiteWindow.rowBlock 26 111 2 = true := by
  decide +kernel

#print axioms checkedLiteR26N111L2
