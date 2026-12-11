module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R184N816L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR184N818L1 : HammingKernelLiteWindow.rowBlock 184 818 1 = true := by
  decide +kernel

#print axioms checkedLiteR184N818L1
