module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R37N159L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR37N161L2 : HammingKernelLiteWindow.rowBlock 37 161 2 = true := by
  decide +kernel

#print axioms checkedLiteR37N161L2
