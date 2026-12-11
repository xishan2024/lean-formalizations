module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R134N590L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR134N592L2 : HammingKernelLiteWindow.rowBlock 134 592 2 = true := by
  decide +kernel

#print axioms checkedLiteR134N592L2
