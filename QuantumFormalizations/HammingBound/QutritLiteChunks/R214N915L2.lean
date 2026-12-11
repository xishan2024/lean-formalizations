module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R214N913L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR214N915L2 : HammingKernelLiteWindow.rowBlock 214 915 2 = true := by
  decide +kernel

#print axioms checkedLiteR214N915L2
