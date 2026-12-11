module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R195N864L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR195N866L1 : HammingKernelLiteWindow.rowBlock 195 866 1 = true := by
  decide +kernel

#print axioms checkedLiteR195N866L1
