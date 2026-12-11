module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R128N543L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR128N545L2 : HammingKernelLiteWindow.rowBlock 128 545 2 = true := by
  decide +kernel

#print axioms checkedLiteR128N545L2
