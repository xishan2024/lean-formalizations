module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R197N841L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR197N843L2 : HammingKernelLiteWindow.rowBlock 197 843 2 = true := by
  decide +kernel

#print axioms checkedLiteR197N843L2
