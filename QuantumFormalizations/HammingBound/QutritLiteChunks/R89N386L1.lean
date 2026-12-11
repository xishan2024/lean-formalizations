module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R89N385L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR89N386L1 : HammingKernelLiteWindow.rowBlock 89 386 1 = true := by
  decide +kernel

#print axioms checkedLiteR89N386L1
