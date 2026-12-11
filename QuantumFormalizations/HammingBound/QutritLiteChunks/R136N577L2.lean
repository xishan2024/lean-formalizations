module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R135N600L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR136N577L2 : HammingKernelLiteWindow.rowBlock 136 577 2 = true := by
  decide +kernel

#print axioms checkedLiteR136N577L2
