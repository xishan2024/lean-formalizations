module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R208N897L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR208N899L2 : HammingKernelLiteWindow.rowBlock 208 899 2 = true := by
  decide +kernel

#print axioms checkedLiteR208N899L2
