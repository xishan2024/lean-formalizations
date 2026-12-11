module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R163N697L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR163N699L2 : HammingKernelLiteWindow.rowBlock 163 699 2 = true := by
  decide +kernel

#print axioms checkedLiteR163N699L2
