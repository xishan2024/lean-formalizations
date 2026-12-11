module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R178N788L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR178N790L2 : HammingKernelLiteWindow.rowBlock 178 790 2 = true := by
  decide +kernel

#print axioms checkedLiteR178N790L2
