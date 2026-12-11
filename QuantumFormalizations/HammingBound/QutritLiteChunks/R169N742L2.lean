module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R169N740L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR169N742L2 : HammingKernelLiteWindow.rowBlock 169 742 2 = true := by
  decide +kernel

#print axioms checkedLiteR169N742L2
