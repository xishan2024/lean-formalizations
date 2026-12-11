module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R48N214L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR49N208L2 : HammingKernelLiteWindow.rowBlock 49 208 2 = true := by
  decide +kernel

#print axioms checkedLiteR49N208L2
