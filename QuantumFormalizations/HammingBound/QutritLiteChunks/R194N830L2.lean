module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R194N828L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR194N830L2 : HammingKernelLiteWindow.rowBlock 194 830 2 = true := by
  decide +kernel

#print axioms checkedLiteR194N830L2
