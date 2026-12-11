module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R206N913L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR206N915L1 : HammingKernelLiteWindow.rowBlock 206 915 1 = true := by
  decide +kernel

#print axioms checkedLiteR206N915L1
