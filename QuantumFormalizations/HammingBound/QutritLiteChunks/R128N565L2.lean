module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R128N563L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR128N565L2 : HammingKernelLiteWindow.rowBlock 128 565 2 = true := by
  decide +kernel

#print axioms checkedLiteR128N565L2
