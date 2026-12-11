module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R132N584L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR132N586L2 : HammingKernelLiteWindow.rowBlock 132 586 2 = true := by
  decide +kernel

#print axioms checkedLiteR132N586L2
