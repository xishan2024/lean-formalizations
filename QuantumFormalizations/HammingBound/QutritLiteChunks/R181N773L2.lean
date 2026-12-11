module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R181N771L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR181N773L2 : HammingKernelLiteWindow.rowBlock 181 773 2 = true := by
  decide +kernel

#print axioms checkedLiteR181N773L2
