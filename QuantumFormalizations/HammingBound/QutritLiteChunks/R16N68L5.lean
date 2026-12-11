module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R15N64L4
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR16N68L5 : HammingKernelLiteWindow.rowBlock 16 68 5 = true := by
  decide +kernel

#print axioms checkedLiteR16N68L5
