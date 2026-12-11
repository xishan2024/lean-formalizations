module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R108N460L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR108N462L2 : HammingKernelLiteWindow.rowBlock 108 462 2 = true := by
  decide +kernel

#print axioms checkedLiteR108N462L2
