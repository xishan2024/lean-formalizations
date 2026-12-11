module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R48N210L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR48N212L2 : HammingKernelLiteWindow.rowBlock 48 212 2 = true := by
  decide +kernel

#print axioms checkedLiteR48N212L2
