module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R179N771L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR179N773L2 : HammingKernelLiteWindow.rowBlock 179 773 2 = true := by
  decide +kernel

#print axioms checkedLiteR179N773L2
