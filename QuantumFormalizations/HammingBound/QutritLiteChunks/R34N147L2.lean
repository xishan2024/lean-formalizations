module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R34N145L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR34N147L2 : HammingKernelLiteWindow.rowBlock 34 147 2 = true := by
  decide +kernel

#print axioms checkedLiteR34N147L2
