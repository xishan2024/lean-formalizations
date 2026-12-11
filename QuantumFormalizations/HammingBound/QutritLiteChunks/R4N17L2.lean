module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R3N13L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR4N17L2 : HammingKernelLiteWindow.rowBlock 4 17 2 = true := by
  decide +kernel

#print axioms checkedLiteR4N17L2
