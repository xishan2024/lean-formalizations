module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R156N667L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR156N669L2 : HammingKernelLiteWindow.rowBlock 156 669 2 = true := by
  decide +kernel

#print axioms checkedLiteR156N669L2
