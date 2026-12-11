module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R132N578L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR132N580L2 : HammingKernelLiteWindow.rowBlock 132 580 2 = true := by
  decide +kernel

#print axioms checkedLiteR132N580L2
