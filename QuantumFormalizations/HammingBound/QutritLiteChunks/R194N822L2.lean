module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R193N858L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR194N822L2 : HammingKernelLiteWindow.rowBlock 194 822 2 = true := by
  decide +kernel

#print axioms checkedLiteR194N822L2
