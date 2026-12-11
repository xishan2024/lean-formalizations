module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R122N519L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR122N521L2 : HammingKernelLiteWindow.rowBlock 122 521 2 = true := by
  decide +kernel

#print axioms checkedLiteR122N521L2
