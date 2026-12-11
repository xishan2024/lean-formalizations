module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R166N738L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR167N708L2 : HammingKernelLiteWindow.rowBlock 167 708 2 = true := by
  decide +kernel

#print axioms checkedLiteR167N708L2
