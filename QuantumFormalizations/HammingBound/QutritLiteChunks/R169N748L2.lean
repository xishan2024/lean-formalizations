module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R169N746L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR169N748L2 : HammingKernelLiteWindow.rowBlock 169 748 2 = true := by
  decide +kernel

#print axioms checkedLiteR169N748L2
