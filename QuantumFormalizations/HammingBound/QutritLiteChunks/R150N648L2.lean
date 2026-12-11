module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R150N646L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR150N648L2 : HammingKernelLiteWindow.rowBlock 150 648 2 = true := by
  decide +kernel

#print axioms checkedLiteR150N648L2
