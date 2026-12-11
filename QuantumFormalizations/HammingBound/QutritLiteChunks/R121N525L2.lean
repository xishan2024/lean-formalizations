module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R121N523L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR121N525L2 : HammingKernelLiteWindow.rowBlock 121 525 2 = true := by
  decide +kernel

#print axioms checkedLiteR121N525L2
