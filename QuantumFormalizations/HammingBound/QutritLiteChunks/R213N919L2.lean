module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R213N917L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR213N919L2 : HammingKernelLiteWindow.rowBlock 213 919 2 = true := by
  decide +kernel

#print axioms checkedLiteR213N919L2
