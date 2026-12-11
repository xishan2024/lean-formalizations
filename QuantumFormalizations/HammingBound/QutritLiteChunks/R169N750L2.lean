module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R169N748L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR169N750L2 : HammingKernelLiteWindow.rowBlock 169 750 2 = true := by
  decide +kernel

#print axioms checkedLiteR169N750L2
