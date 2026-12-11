module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R64N284L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR65N276L2 : HammingKernelLiteWindow.rowBlock 65 276 2 = true := by
  decide +kernel

#print axioms checkedLiteR65N276L2
