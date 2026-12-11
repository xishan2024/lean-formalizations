module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R107N464L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR107N466L2 : HammingKernelLiteWindow.rowBlock 107 466 2 = true := by
  decide +kernel

#print axioms checkedLiteR107N466L2
