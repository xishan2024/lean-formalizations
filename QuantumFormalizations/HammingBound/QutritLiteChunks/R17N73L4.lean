module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R16N68L5
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR17N73L4 : HammingKernelLiteWindow.rowBlock 17 73 4 = true := by
  decide +kernel

#print axioms checkedLiteR17N73L4
