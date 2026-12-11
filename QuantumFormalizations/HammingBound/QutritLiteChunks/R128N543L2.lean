module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R127N564L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR128N543L2 : HammingKernelLiteWindow.rowBlock 128 543 2 = true := by
  decide +kernel

#print axioms checkedLiteR128N543L2
