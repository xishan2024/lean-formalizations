module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R37N163L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR37N165L1 : HammingKernelLiteWindow.rowBlock 37 165 1 = true := by
  decide +kernel

#print axioms checkedLiteR37N165L1
