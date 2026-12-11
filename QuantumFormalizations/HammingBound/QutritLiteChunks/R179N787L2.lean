module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R179N785L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR179N787L2 : HammingKernelLiteWindow.rowBlock 179 787 2 = true := by
  decide +kernel

#print axioms checkedLiteR179N787L2
