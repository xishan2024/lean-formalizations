module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R136N591L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR136N593L2 : HammingKernelLiteWindow.rowBlock 136 593 2 = true := by
  decide +kernel

#print axioms checkedLiteR136N593L2
