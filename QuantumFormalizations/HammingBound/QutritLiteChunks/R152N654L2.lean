module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R152N652L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR152N654L2 : HammingKernelLiteWindow.rowBlock 152 654 2 = true := by
  decide +kernel

#print axioms checkedLiteR152N654L2
