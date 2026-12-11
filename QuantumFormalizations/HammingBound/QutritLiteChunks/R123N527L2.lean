module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R123N525L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR123N527L2 : HammingKernelLiteWindow.rowBlock 123 527 2 = true := by
  decide +kernel

#print axioms checkedLiteR123N527L2
