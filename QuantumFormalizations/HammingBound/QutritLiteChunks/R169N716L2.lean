module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R168N746L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR169N716L2 : HammingKernelLiteWindow.rowBlock 169 716 2 = true := by
  decide +kernel

#print axioms checkedLiteR169N716L2
