module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R170N735L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR170N737L2 : HammingKernelLiteWindow.rowBlock 170 737 2 = true := by
  decide +kernel

#print axioms checkedLiteR170N737L2
