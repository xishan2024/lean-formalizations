module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R134N594L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR134N596L1 : HammingKernelLiteWindow.rowBlock 134 596 1 = true := by
  decide +kernel

#print axioms checkedLiteR134N596L1
