module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R149N646L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR149N648L2 : HammingKernelLiteWindow.rowBlock 149 648 2 = true := by
  decide +kernel

#print axioms checkedLiteR149N648L2
