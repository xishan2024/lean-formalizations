module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R181N791L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR181N793L2 : HammingKernelLiteWindow.rowBlock 181 793 2 = true := by
  decide +kernel

#print axioms checkedLiteR181N793L2
