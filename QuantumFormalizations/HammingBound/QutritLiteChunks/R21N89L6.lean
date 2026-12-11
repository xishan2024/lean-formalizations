module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R20N85L5
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR21N89L6 : HammingKernelLiteWindow.rowBlock 21 89 6 = true := by
  decide +kernel

#print axioms checkedLiteR21N89L6
