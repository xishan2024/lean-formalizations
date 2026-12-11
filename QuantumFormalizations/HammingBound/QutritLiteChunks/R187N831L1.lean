module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R187N829L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR187N831L1 : HammingKernelLiteWindow.rowBlock 187 831 1 = true := by
  decide +kernel

#print axioms checkedLiteR187N831L1
