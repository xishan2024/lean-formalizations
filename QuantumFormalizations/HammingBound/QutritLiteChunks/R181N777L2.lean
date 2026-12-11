module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R181N775L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR181N777L2 : HammingKernelLiteWindow.rowBlock 181 777 2 = true := by
  decide +kernel

#print axioms checkedLiteR181N777L2
