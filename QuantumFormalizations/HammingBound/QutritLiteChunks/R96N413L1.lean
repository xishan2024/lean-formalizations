module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R96N412L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR96N413L1 : HammingKernelLiteWindow.rowBlock 96 413 1 = true := by
  decide +kernel

#print axioms checkedLiteR96N413L1
