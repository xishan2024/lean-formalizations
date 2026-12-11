module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R48N208L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR48N210L2 : HammingKernelLiteWindow.rowBlock 48 210 2 = true := by
  decide +kernel

#print axioms checkedLiteR48N210L2
