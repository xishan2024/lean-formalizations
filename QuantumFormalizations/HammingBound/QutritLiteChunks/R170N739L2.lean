module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R170N737L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR170N739L2 : HammingKernelLiteWindow.rowBlock 170 739 2 = true := by
  decide +kernel

#print axioms checkedLiteR170N739L2
