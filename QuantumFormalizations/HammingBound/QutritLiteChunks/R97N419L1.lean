module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R97N418L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR97N419L1 : HammingKernelLiteWindow.rowBlock 97 419 1 = true := by
  decide +kernel

#print axioms checkedLiteR97N419L1
