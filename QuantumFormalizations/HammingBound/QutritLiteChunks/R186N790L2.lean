module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R186N788L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR186N790L2 : HammingKernelLiteWindow.rowBlock 186 790 2 = true := by
  decide +kernel

#print axioms checkedLiteR186N790L2
