module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R220N938L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR220N940L2 : HammingKernelLiteWindow.rowBlock 220 940 2 = true := by
  decide +kernel

#print axioms checkedLiteR220N940L2
