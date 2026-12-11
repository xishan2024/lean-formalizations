module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R122N527L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR122N529L2 : HammingKernelLiteWindow.rowBlock 122 529 2 = true := by
  decide +kernel

#print axioms checkedLiteR122N529L2
