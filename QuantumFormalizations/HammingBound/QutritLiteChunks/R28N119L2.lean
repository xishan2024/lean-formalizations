module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R27N119L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR28N119L2 : HammingKernelLiteWindow.rowBlock 28 119 2 = true := by
  decide +kernel

#print axioms checkedLiteR28N119L2
