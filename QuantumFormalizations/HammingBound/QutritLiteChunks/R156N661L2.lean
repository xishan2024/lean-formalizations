module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R155N689L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR156N661L2 : HammingKernelLiteWindow.rowBlock 156 661 2 = true := by
  decide +kernel

#print axioms checkedLiteR156N661L2
