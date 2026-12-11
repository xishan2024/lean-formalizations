module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R121N525L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR121N527L2 : HammingKernelLiteWindow.rowBlock 121 527 2 = true := by
  decide +kernel

#print axioms checkedLiteR121N527L2
