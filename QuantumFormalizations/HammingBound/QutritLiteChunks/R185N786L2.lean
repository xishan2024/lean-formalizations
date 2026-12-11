module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R185N784L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR185N786L2 : HammingKernelLiteWindow.rowBlock 185 786 2 = true := by
  decide +kernel

#print axioms checkedLiteR185N786L2
