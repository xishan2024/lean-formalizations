module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R184N804L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR184N806L2 : HammingKernelLiteWindow.rowBlock 184 806 2 = true := by
  decide +kernel

#print axioms checkedLiteR184N806L2
