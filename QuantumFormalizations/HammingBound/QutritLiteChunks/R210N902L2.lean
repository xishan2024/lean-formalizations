module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R210N900L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR210N902L2 : HammingKernelLiteWindow.rowBlock 210 902 2 = true := by
  decide +kernel

#print axioms checkedLiteR210N902L2
