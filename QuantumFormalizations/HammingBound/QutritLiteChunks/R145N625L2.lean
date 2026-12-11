module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R145N623L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR145N625L2 : HammingKernelLiteWindow.rowBlock 145 625 2 = true := by
  decide +kernel

#print axioms checkedLiteR145N625L2
