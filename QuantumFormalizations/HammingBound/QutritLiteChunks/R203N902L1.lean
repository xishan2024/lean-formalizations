module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R203N900L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR203N902L1 : HammingKernelLiteWindow.rowBlock 203 902 1 = true := by
  decide +kernel

#print axioms checkedLiteR203N902L1
