module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R136N577L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR136N579L2 : HammingKernelLiteWindow.rowBlock 136 579 2 = true := by
  decide +kernel

#print axioms checkedLiteR136N579L2
