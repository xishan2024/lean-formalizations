module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R13N56L3
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR14N60L4 : HammingKernelLiteWindow.rowBlock 14 60 4 = true := by
  decide +kernel

#print axioms checkedLiteR14N60L4
