module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R193N856L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR193N858L1 : HammingKernelLiteWindow.rowBlock 193 858 1 = true := by
  decide +kernel

#print axioms checkedLiteR193N858L1
