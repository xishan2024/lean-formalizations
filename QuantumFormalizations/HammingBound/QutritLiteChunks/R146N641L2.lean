module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R146N639L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR146N641L2 : HammingKernelLiteWindow.rowBlock 146 641 2 = true := by
  decide +kernel

#print axioms checkedLiteR146N641L2
