module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R35N149L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR35N151L2 : HammingKernelLiteWindow.rowBlock 35 151 2 = true := by
  decide +kernel

#print axioms checkedLiteR35N151L2
