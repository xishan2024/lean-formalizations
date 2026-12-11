module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R37N165L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR38N161L2 : HammingKernelLiteWindow.rowBlock 38 161 2 = true := by
  decide +kernel

#print axioms checkedLiteR38N161L2
