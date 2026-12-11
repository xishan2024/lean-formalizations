module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R161N700L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR161N702L2 : HammingKernelLiteWindow.rowBlock 161 702 2 = true := by
  decide +kernel

#print axioms checkedLiteR161N702L2
