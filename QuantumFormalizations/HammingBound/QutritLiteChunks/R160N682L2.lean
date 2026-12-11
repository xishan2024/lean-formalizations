module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R160N680L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR160N682L2 : HammingKernelLiteWindow.rowBlock 160 682 2 = true := by
  decide +kernel

#print axioms checkedLiteR160N682L2
