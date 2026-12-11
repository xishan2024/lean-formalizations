module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R194N862L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR195N826L2 : HammingKernelLiteWindow.rowBlock 195 826 2 = true := by
  decide +kernel

#print axioms checkedLiteR195N826L2
