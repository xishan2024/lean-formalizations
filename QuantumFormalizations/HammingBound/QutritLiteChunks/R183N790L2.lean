module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R183N788L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR183N790L2 : HammingKernelLiteWindow.rowBlock 183 790 2 = true := by
  decide +kernel

#print axioms checkedLiteR183N790L2
