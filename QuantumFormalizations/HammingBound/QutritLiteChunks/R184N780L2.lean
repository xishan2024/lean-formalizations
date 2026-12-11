module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R183N812L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR184N780L2 : HammingKernelLiteWindow.rowBlock 184 780 2 = true := by
  decide +kernel

#print axioms checkedLiteR184N780L2
