module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R135N598L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR135N600L1 : HammingKernelLiteWindow.rowBlock 135 600 1 = true := by
  decide +kernel

#print axioms checkedLiteR135N600L1
