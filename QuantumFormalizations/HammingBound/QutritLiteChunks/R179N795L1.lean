module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R179N793L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR179N795L1 : HammingKernelLiteWindow.rowBlock 179 795 1 = true := by
  decide +kernel

#print axioms checkedLiteR179N795L1
