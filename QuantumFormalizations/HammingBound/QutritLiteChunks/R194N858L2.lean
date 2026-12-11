module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R194N856L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR194N858L2 : HammingKernelLiteWindow.rowBlock 194 858 2 = true := by
  decide +kernel

#print axioms checkedLiteR194N858L2
