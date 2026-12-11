module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R123N527L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR123N529L2 : HammingKernelLiteWindow.rowBlock 123 529 2 = true := by
  decide +kernel

#print axioms checkedLiteR123N529L2
