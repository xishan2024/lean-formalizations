module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R156N677L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR156N679L2 : HammingKernelLiteWindow.rowBlock 156 679 2 = true := by
  decide +kernel

#print axioms checkedLiteR156N679L2
