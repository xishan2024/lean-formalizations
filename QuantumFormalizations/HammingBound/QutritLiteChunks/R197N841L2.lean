module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R197N839L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR197N841L2 : HammingKernelLiteWindow.rowBlock 197 841 2 = true := by
  decide +kernel

#print axioms checkedLiteR197N841L2
