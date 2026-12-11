module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R195N836L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR195N838L2 : HammingKernelLiteWindow.rowBlock 195 838 2 = true := by
  decide +kernel

#print axioms checkedLiteR195N838L2
