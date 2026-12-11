module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R197N875L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR198N839L2 : HammingKernelLiteWindow.rowBlock 198 839 2 = true := by
  decide +kernel

#print axioms checkedLiteR198N839L2
