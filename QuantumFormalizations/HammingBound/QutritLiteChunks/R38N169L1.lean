module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R38N167L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR38N169L1 : HammingKernelLiteWindow.rowBlock 38 169 1 = true := by
  decide +kernel

#print axioms checkedLiteR38N169L1
