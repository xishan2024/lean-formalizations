module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R59N262L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR60N255L2 : HammingKernelLiteWindow.rowBlock 60 255 2 = true := by
  decide +kernel

#print axioms checkedLiteR60N255L2
