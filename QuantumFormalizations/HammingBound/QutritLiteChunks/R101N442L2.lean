module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R101N440L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR101N442L2 : HammingKernelLiteWindow.rowBlock 101 442 2 = true := by
  decide +kernel

#print axioms checkedLiteR101N442L2
