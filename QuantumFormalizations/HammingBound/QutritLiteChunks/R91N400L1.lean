module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R91N399L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR91N400L1 : HammingKernelLiteWindow.rowBlock 91 400 1 = true := by
  decide +kernel

#print axioms checkedLiteR91N400L1
