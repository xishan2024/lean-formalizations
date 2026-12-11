module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R178N774L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR178N776L2 : HammingKernelLiteWindow.rowBlock 178 776 2 = true := by
  decide +kernel

#print axioms checkedLiteR178N776L2
