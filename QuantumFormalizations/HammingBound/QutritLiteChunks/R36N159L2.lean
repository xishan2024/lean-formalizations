module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R36N157L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR36N159L2 : HammingKernelLiteWindow.rowBlock 36 159 2 = true := by
  decide +kernel

#print axioms checkedLiteR36N159L2
