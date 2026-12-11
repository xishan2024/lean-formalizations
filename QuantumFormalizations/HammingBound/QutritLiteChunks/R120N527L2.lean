module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R120N525L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR120N527L2 : HammingKernelLiteWindow.rowBlock 120 527 2 = true := by
  decide +kernel

#print axioms checkedLiteR120N527L2
