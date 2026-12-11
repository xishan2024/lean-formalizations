module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R122N541L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR123N521L2 : HammingKernelLiteWindow.rowBlock 123 521 2 = true := by
  decide +kernel

#print axioms checkedLiteR123N521L2
