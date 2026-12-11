module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R101N428L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR101N430L2 : HammingKernelLiteWindow.rowBlock 101 430 2 = true := by
  decide +kernel

#print axioms checkedLiteR101N430L2
