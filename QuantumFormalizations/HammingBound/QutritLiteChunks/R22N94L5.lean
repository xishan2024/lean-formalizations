module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R21N89L6
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR22N94L5 : HammingKernelLiteWindow.rowBlock 22 94 5 = true := by
  decide +kernel

#print axioms checkedLiteR22N94L5
