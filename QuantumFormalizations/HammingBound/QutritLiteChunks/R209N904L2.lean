module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R209N902L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR209N904L2 : HammingKernelLiteWindow.rowBlock 209 904 2 = true := by
  decide +kernel

#print axioms checkedLiteR209N904L2
