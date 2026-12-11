module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R101N438L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR101N440L2 : HammingKernelLiteWindow.rowBlock 101 440 2 = true := by
  decide +kernel

#print axioms checkedLiteR101N440L2
