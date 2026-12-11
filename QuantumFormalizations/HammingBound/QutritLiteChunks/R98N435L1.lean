module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R98N434L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR98N435L1 : HammingKernelLiteWindow.rowBlock 98 435 1 = true := by
  decide +kernel

#print axioms checkedLiteR98N435L1
