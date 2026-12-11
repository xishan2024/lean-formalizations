module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R159N674L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR159N676L2 : HammingKernelLiteWindow.rowBlock 159 676 2 = true := by
  decide +kernel

#print axioms checkedLiteR159N676L2
