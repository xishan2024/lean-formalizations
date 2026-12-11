module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R162N699L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR162N701L2 : HammingKernelLiteWindow.rowBlock 162 701 2 = true := by
  decide +kernel

#print axioms checkedLiteR162N701L2
