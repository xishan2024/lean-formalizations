module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N991L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR224N949L2 : HammingKernelLiteWindow.rowBlock 224 949 2 = true := by
  decide +kernel

#print axioms checkedLiteR224N949L2
