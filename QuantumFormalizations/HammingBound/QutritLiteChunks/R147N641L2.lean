module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R147N639L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR147N641L2 : HammingKernelLiteWindow.rowBlock 147 641 2 = true := by
  decide +kernel

#print axioms checkedLiteR147N641L2
