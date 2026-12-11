module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R73N313L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR73N314L1 : HammingKernelLiteWindow.rowBlock 73 314 1 = true := by
  decide +kernel

#print axioms checkedLiteR73N314L1
