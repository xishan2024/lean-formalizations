module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R48N212L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR48N214L1 : HammingKernelLiteWindow.rowBlock 48 214 1 = true := by
  decide +kernel

#print axioms checkedLiteR48N214L1
