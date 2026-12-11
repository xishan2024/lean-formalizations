module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R184N796L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR184N798L2 : HammingKernelLiteWindow.rowBlock 184 798 2 = true := by
  decide +kernel

#print axioms checkedLiteR184N798L2
