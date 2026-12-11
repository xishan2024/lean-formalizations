module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R184N786L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR184N788L2 : HammingKernelLiteWindow.rowBlock 184 788 2 = true := by
  decide +kernel

#print axioms checkedLiteR184N788L2
