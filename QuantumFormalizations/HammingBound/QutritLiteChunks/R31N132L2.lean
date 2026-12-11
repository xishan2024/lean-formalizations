module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R30N134L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR31N132L2 : HammingKernelLiteWindow.rowBlock 31 132 2 = true := by
  decide +kernel

#print axioms checkedLiteR31N132L2
