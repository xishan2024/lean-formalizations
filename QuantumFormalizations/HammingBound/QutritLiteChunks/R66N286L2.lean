module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R66N284L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR66N286L2 : HammingKernelLiteWindow.rowBlock 66 286 2 = true := by
  decide +kernel

#print axioms checkedLiteR66N286L2
