module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R166N724L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR166N726L2 : HammingKernelLiteWindow.rowBlock 166 726 2 = true := by
  decide +kernel

#print axioms checkedLiteR166N726L2
