module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R41N180L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR41N182L2 : HammingKernelLiteWindow.rowBlock 41 182 2 = true := by
  decide +kernel

#print axioms checkedLiteR41N182L2
