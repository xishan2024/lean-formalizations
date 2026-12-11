module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R194N844L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR194N846L2 : HammingKernelLiteWindow.rowBlock 194 846 2 = true := by
  decide +kernel

#print axioms checkedLiteR194N846L2
