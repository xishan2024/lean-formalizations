module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R161N688L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR161N690L2 : HammingKernelLiteWindow.rowBlock 161 690 2 = true := by
  decide +kernel

#print axioms checkedLiteR161N690L2
