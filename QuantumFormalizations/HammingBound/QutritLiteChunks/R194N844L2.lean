module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R194N842L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR194N844L2 : HammingKernelLiteWindow.rowBlock 194 844 2 = true := by
  decide +kernel

#print axioms checkedLiteR194N844L2
