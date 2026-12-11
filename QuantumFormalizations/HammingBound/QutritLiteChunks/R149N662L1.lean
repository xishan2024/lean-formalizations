module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R149N660L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR149N662L1 : HammingKernelLiteWindow.rowBlock 149 662 1 = true := by
  decide +kernel

#print axioms checkedLiteR149N662L1
