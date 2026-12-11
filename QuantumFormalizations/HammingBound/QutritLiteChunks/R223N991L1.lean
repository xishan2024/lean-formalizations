module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N989L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR223N991L1 : HammingKernelLiteWindow.rowBlock 223 991 1 = true := by
  decide +kernel

#print axioms checkedLiteR223N991L1
